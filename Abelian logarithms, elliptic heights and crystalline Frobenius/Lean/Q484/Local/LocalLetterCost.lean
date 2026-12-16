import Q484.Local.RegisterCost
import Q484.Local.ReceiveScale
import Q484.AddChange.LetterIdeal

namespace Q484.Local
open NumberField Module Q484.Division IsDedekindDomain Q484.AddChange Q484.Smooth

theorem localLetterCost {K F X : Type} [Field K] [Field F] [NumberField K] [NumberField F]
    [Algebra K F] (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K))
    [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (I : X → Ideal (𝓞 F)) (hI : ∀ x, I x ≠ ⊥) (H : ℝ)
    (hi : ∀ x, normalizedLogNorm (I x) ≤ H)
    (bits D a b₀ J : ℕ) (hb : 0 < b₀) :
    ∃ f : X → FinitePlace F → ℝ, (∀ x w, 0 ≤ f x w) ∧
      (∀ x s, coefficientCost s (f x) (fun _ => 0) ≤
        bits * Real.log 2 + (D + (a : ℝ) * J) * H +
          J * Real.log (b₀ : ℝ) + J * Real.log (J : ℝ)) ∧
      ∀ (v : ↥(primesOverFinset place (𝓞 F))) x z,
        IdealClears (letterIdeal (I x) bits D a b₀ J) z →
        let w := vPrime (NeZero.ne place) v
        ‖algebraMap F (receiveField F p place v) z‖ ≤
          Real.exp (f x (FinitePlace.mk w) / (ballWeight p w * (finrank ℚ F : ℝ))) := by
  classical
  have h := fun x => letterIdeal_bounds (hI x) (hi x) bits D a b₀ J hb
  choose f hf bound cost using fun x => registerFiniteCost _ (h x).1 (fun _ => 0)
  refine ⟨f,hf,?_,?_⟩
  · intro x s
    exact (cost x s).trans (by simpa [coefficientCost] using (h x).2)
  · intro v x z clear w
    apply (receive_scale_le F p place v z _ (Real.exp_pos _).le).mp
    have hpos := receive_scale_pos F p place v
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, div_mul_cancel₀ _ hpos.ne']
    exact bound x (FinitePlace.mk w) _ (fun _ hle => hle) z clear

end Q484.Local
