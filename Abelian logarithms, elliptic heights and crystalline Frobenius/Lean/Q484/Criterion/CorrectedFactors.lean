import Q484.Criterion.FactorDegree
import Q484.Criterion.FactorResidual
import Q484.Criterion.FactorRank
import Q484.Criterion.FactorEnvelope

namespace Q484.Criterion
open NumberField MvPolynomial Q484.Local

set_option maxHeartbeats 1800000 in
theorem correctedFactors {F Ξ I V W : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I]
    (raw : Ξ → Matrix I I (MvPolynomial V F)) (corr : Matrix I I F)
    (B t c : ℕ) (b : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ)
    (X Y A H : ℝ) (hx : 0 ≤ X) (ha : 0 ≤ A)
    (hc : 1 + c * (X * (Y + 1)) ≤ (2 : ℝ) ^ A)
    (hb : ∀ w, 0 ≤ b w) (ha' : ∀ w, 0 ≤ a w)
    (hbudget : ∀ s, coefficientCost s b a ≤ H)
    (hfin : ∀ (w : FinitePlace F) u i j (d : V →₀ ℕ),
      w ((((raw u).map (fun p => p.coeff d)) * corr : Matrix I I F) i j) ≤
        max (w ((2 : F) ^ B))⁻¹ ((2 : ℝ) ^ b w * (w ((t.factorial : F) ^ c))⁻¹))
    (hinf : ∀ (w : InfinitePlace F) u i j (d : V →₀ ℕ),
      ‖w.embedding ((((raw u).map (fun p => p.coeff d)) * corr : Matrix I I F) i j)‖ ≤
        (2 : ℝ) ^ a w + c * (X * ((2 : ℝ) ^ a w * Y + 1))) 
    (degree : ℕ) (hdeg : ∀ u i j, (raw u i j).totalDegree ≤ degree)
    (K : W → Type) [∀ w, NormedField (K w)] (σ : ∀ w, F →+* K w)
    (ultra : ∀ w, ∀ x y : K w, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (π : W → Equiv.Perm I) (x : ∀ w, V → K w)
    (Z : Ξ → Matrix I I F) (original : ∀ w, Ξ → Matrix I I (K w))
    (δ M R : ℝ)
    (he : ∀ w u i j, ‖(original w u -
      ((waveShear (π w) (raw u)).map (MvPolynomial.map (σ w))).map (eval (x w))) i j‖ ≤ δ)
    (ho : ∀ w u i j, ‖original w u i j‖ ≤ M)
    (hR : ∀ w i j, ‖σ w (corr i j)‖ ≤ R) :
    let P := fun u => raw u * corr.map (C : F →+* MvPolynomial V F)
    let U := fun w u => original w u * (waveShear (π w) corr).map (σ w)
    jointEnvelope (K := F) (fun z => ∃ u i j d, (P u i j).coeff d = z)
      ((B + H + Real.log ((t.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2) ∧
    (∀ u i j, (P u i j).totalDegree ≤ degree) ∧
    (∀ (l : InfinitePlace F) u i j d, ‖l.embedding ((P u i j).coeff d)‖ ≤
      (2 : ℝ) ^ a l + c * (X * ((2 : ℝ) ^ a l * Y + 1))) ∧
    ∀ w u, ((Z u).map (σ w) - U w u).rank ≤
      ((Z u).map (σ w) - original w u).rank + (1 - corr).rank ∧
      (∀ i j, ‖(U w u - ((waveShear (π w) (P u)).map
        (MvPolynomial.map (σ w))).map (eval (x w))) i j‖ ≤ δ * max 1 R) ∧
      ∀ i j, ‖U w u i j‖ ≤ M * max 1 R := by
  intro P U
  refine ⟨factorEnvelope raw corr B t c b a X Y A H hx ha hc hb ha' hbudget hfin hinf,
    fun u => factorDegree (raw u) corr (hdeg u), ?_, ?_⟩
  · intro l u i j d
    change ‖l.embedding (((raw u * corr.map C : Matrix I I (MvPolynomial V F)).map
      (fun p => p.coeff d)) i j)‖ ≤ _
    rw [factorCoeff]
    exact hinf l u i j d
  · intro w u
    exact ⟨factorRank (π w) (σ w) (Z u) (original w u) corr,
      factorResidual (ultra w) (σ w) (x w) (π w) raw u corr (original w u)
        (he w u) (ho w u) (hR w)⟩

end Q484.Criterion

