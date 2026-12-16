import Q484.Local.LocalLetterCost
import Q484.Local.TestedLetterTrace
namespace Q484.Local
open NumberField IsDedekindDomain Q484.Division Q484.Smooth Q484.AddChange Q484.Mixed

variable {Base F T Ξ Y : Type} [Field Base] [NumberField Base] [Field F] [NumberField F]
    [Algebra Base F] (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base))
    [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {k : ℕ} (m₂ : ℕ) (letter : Ξ → Matrix Y Y F)
    (encode : T → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)

theorem chargedWord [Fintype Y] [DecidableEq Y] {X : Type} (I : X → Ideal (𝓞 F))
    (bits D a b₀ J : ℕ) (hb : 0 < b₀) (hI : ∀ x, I x ≠ ⊥)
    (source : T → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Y → X)
    (clear : ∀ t l, boundedLetter m₂ l → ∀ i j,
      IdealClears (letterIdeal (I (source t l i)) bits D a b₀ J) (letter (encode t l) i j))
    (H : ℝ) (hi : ∀ x, normalizedLogNorm (I x) ≤ H) (m₁ : ℝ)
    (digits : T → ℤ → List Ξ)
    (hlen : ∀ t u, (digits t u).length ≤ k * (3 * 2^k))
    (hmem : ∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m₂ l ∧ encode t l = a)
    (m : ℝ) (hm₁ : 0 ≤ m₁) (budget : (k * (3 * 2^k) : ℕ) * m₁ ≤ m) :
    ∃ f : X → FinitePlace F → ℝ, (∀ x w, 0 ≤ f x w) ∧
      (∀ x s, coefficientCost s (f x) (fun _ => 0) ≤
        bits * Real.log 2 + (D + (a : ℝ) * J) * H +
          J * Real.log (b₀ : ℝ) + J * Real.log (J : ℝ)) ∧
      ((∀ (v : ↥(primesOverFinset place (𝓞 F))) x,
        let w := vPrime (NeZero.ne place) v
        f x (FinitePlace.mk w) ≤ Real.log 2 * m₁ * (ballWeight p w * (Module.finrank ℚ F : ℝ))) →
    let Z := fun t u => ((digits t u).map letter).prod
    (∀ v t u i j, ‖algebraMap F (receiveField F p place v) (Z t u i j)‖ ≤ (2 : ℝ)^m) ∧
    (∀ v t u, ‖algebraMap F (receiveField F p place v) (Z t u).trace‖ ≤ (2 : ℝ)^m) ∧
    ∀ v t u (B : Matrix Y Y (receiveField F p place v)) (R : ℝ), 0 ≤ R →
      (∀ i j, ‖B i j‖ ≤ R) →
      ‖((Z t u).map (algebraMap F (receiveField F p place v)) * B).trace‖ ≤ (2 : ℝ)^m * R) := by
  obtain ⟨f,hf,hcost,hv⟩ := localLetterCost p place I hI H hi bits D a b₀ J hb
  refine ⟨f,hf,hcost,?_⟩
  intro hm
  apply letterWord p place m₂ letter encode digits hlen hmem m₁ m hm₁ budget
  intro v t l hl i j
  refine (hv v (source t l i) _ (clear t l hl i j)).trans ?_
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact Real.exp_le_exp.mpr ((div_le_iff₀ (receive_scale_pos F p place v)).mpr (hm v _))

end Q484.Local
