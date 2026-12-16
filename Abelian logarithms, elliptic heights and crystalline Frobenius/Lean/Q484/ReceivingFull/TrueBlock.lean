import Q484.ReceivingFull.Alphabet
import Q484.Local.ZeroGridUniform
import Q484.Local.ReceivingCorrection
import Q484.PositiveSection.LetterRates
import Q484.Division.Receive
import Q484.Smooth.JetLayers

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Criterion Q484.Local Q484.Smooth Q484.Main Q484.Division Q484.Readout
open Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.PositiveSection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {K F I A B U : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] {k m : ℕ}

def trueIndex (u : BoundedAlphabet (A × B) k m) :
    (A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B :=
  ((u.1.1,u.2.val),u.1.2)

section
variable [Fintype I] (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (raw : (A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B → Matrix I I F)
    (marked : BoundedAlphabet (A × B) k m → Matrix I I F) (U₀ : Matrix I I F)

theorem trueBlock_receive [DecidableEq I] {W size : ℝ}
    (rates : letterRates p place W (fun i => Option.elim i 1 raw * U₀))
    (hW : W ≤ size) (he : ∀ u, raw (trueIndex u) = marked u) :
    ∀ w u i j, ‖algebraMap F (receiveField F p place w) ((marked u * U₀) i j)‖ ≤
      (2:ℝ)^size := by
  intro w u i j
  rw [← he u]
  exact (rates.1 w (some (trueIndex u)) i j).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hW)

theorem trueBlock_match (he : ∀ u, raw (trueIndex u) = marked u) :
    ∀ t a, boundedLetter m a → a.isLeft = true → ∀ r,
      raw ((t,a),r) * U₀ = marked (boundedPick m ((t,a),r)) * U₀ := by
  intro t a ha _ r
  rw [boundedPick_apply m t a ha r]
  exact congrArg (fun z : Matrix I I F => z * U₀) (he ((t,r),⟨a,ha⟩))

theorem trueBlock_mul_receive (Z : U → Matrix I I F) (corr : Matrix I I F)
    {R H size : ℝ} (hR : 0 ≤ R) (budget : R * H ≤ (2:ℝ)^size)
    (hz : ∀ w u i j, ‖algebraMap F (receiveField F p place w) (Z u i j)‖ ≤ R)
    (hc : ∀ w i j, ‖algebraMap F (receiveField F p place w) (corr i j)‖ ≤ H) :
    ∀ w u i j, ‖algebraMap F (receiveField F p place w) ((Z u * corr) i j)‖ ≤
      (2:ℝ)^size := by
  intro w u i j
  rw [Matrix.mul_apply, map_sum]
  apply receiving_sum (receive_ultra F p place w) _ (by positivity)
  intro t
  rw [map_mul, norm_mul]
  exact (mul_le_mul (hz w u i t) (hc w t j) (norm_nonneg _) hR).trans budget

theorem trueBlock_jet_receive {X : Type} [DecidableEq X] {l order : ℕ}
    (idx : I ≃ X × ↥(jetIndices l order)) (a : U → X → (Fin l → ℕ) → F)
    (corr : Matrix I I F) {R H size : ℝ} (hR : 0 ≤ R) (budget : R * H ≤ (2:ℝ)^size)
    (ha : ∀ w u x (j : Fin l → ℕ), (∑ t, j t) < order →
      ‖algebraMap F (receiveField F p place w) (a u x j)‖ ≤ R)
    (hc : ∀ w i j, ‖algebraMap F (receiveField F p place w) (corr i j)‖ ≤ H) :
    ∀ w u i j, ‖algebraMap F (receiveField F p place w)
      ((shiftedJet (jetIndices l order) idx 1 (a u) * corr) i j)‖ ≤ (2:ℝ)^size := by
  refine trueBlock_mul_receive p place
    (fun u => shiftedJet (jetIndices l order) idx 1 (a u)) corr hR budget ?_ hc
  intro w u i j
  simp only [shiftedJet, Matrix.of_apply]
  split
  · apply ha
    exact lt_of_le_of_lt
      (Finset.sum_le_sum (fun t _ => Nat.sub_le ((idx i).2.val t) ((idx j).2.val t)))
      ((mem_jetIndices l order _).mp (idx i).2.property)
  · simpa only [map_zero, norm_zero] using hR

end

theorem trueBlock_extract [Algebra K ℂ]
    {V : AbelianVariety K} {E : VectorExtension V} {n N l : ℕ} [NeZero N]
    {J : Type} [Fintype J] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base J) (params : E.parameters (Fin n)) (good : chartGood params)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    {S : Finset (Fin l → ℕ)} (idx : I ≃ FullGrid (Fin n) N × ↥S)
    (M bitsMax D₀ d : ℕ) (Q₀ : ℝ) (im : K) (r : U → ℝ) (raw : U → Matrix I I F)
    (ψ : F →ₐ[K] ℂ)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (hΔ : SectionDirectionsL (E := E) C params good Δ)
    (hp : ∀ u, polynomialRowBits C params good Q label i e idx M bitsMax D₀ d Q₀ im
      (r u) (raw u)) :
    ∃ bits : U → ℕ, ∃ q : U → MvPolynomial (Unit ⊕ (Option (Fin n) × J)) F,
      (∀ u, bits u ≤ bitsMax) ∧
      (∀ u, raw u = shiftedJet S idx 1 (letterCoeff (q u) ∘ letterCoordinates C Q label i e Δ)) ∧
      (∀ u, (q u).totalDegree ≤ ((n+1)*(D₀+d+2)+2)*(M+1)) ∧
      (∀ (τ : F →+* ℂ) u a, ‖τ ((q u).coeff a)‖ ≤
        Real.exp (((↑(n+1 : ℕ) : ℝ)*(3+Real.log Q₀)+2)*M) * Real.exp (r u) +
          2 / (2:ℝ)^(bits u)) ∧
      ∀ u a, ∃ b c : ℤ, (2:F)^(bits u) * (q u).coeff a =
        (b:F) + (c:F) * algebraMap K F im := by
  have rows := fun u => polynomialRowBits.uniformJet C params good Q label i e idx
    M bitsMax D₀ d Q₀ im (r u) (raw u) ψ hexp Δ hΔ (hp u)
  dsimp only at rows
  choose bits hb hq using rows
  choose q he _hu hd hc hden using hq
  exact ⟨bits,q,hb,he,hd,fun τ u => hc u τ,hden⟩

#print axioms trueBlock_receive
#print axioms trueBlock_match
#print axioms trueBlock_mul_receive
#print axioms trueBlock_jet_receive
#print axioms trueBlock_extract
end Q484.ReceivingFull
