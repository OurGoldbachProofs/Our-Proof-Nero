import Q484.Main.SelectedReadout
import Q484.Stopping.RankTransfer

namespace Q484.Main
open Q484.Readout Q484.Criterion Q484.Stopping Q484.Scales Module MvPolynomial Filter
open scoped Classical

theorem one_section {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (W : Submodule K E) (φ : E →ₗ[K] K)
    (hlt : finrank K (W ⊓ LinearMap.ker φ : Submodule K E) < finrank K W) :
    finrank K (W ⊓ LinearMap.ker φ : Submodule K E) + 1 = finrank K W := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker φ)
  have hu := (W ⊔ LinearMap.ker φ : Submodule K E).finrank_le
  have hr := φ.finrank_range_add_finrank_ker
  have he := (LinearMap.range φ).finrank_le
  rw [Module.finrank_self] at he
  omega

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem selected_dimension {k : ℕ} (hk : 0 < k) {τ : ℂ} (hτ : τ ≠ 0)
    {U : Matrix ι ι ℂ} (hU : U.det ≠ 0) {v : ι → ℂ} {p b d : ℕ} {j q : ℕ → ℕ}
    (hN : Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop)
    (h : ∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r)) :
    let F := fun r => stageSystem k τ U v d (level b d) (cutoff b) r (j r)
    (∀ᶠ r in atTop, ∀ z ∈ equationSpace ℂ (F r), ∀ x : ι → ℂ,
      tensorShear k x z ∈ equationSpace ℂ (F r)) →
    ∀ᶠ r in atTop, 2 ≤ finrank ℚ (equationSpace ℚ (F r)) := by
  cases k with
  | zero => omega
  | succ k =>
    intro F stable
    have hdim := hN.eventually (eventually_two_samples hτ (U := U) (isUnit_iff_ne_zero.mpr hU)
      v k (show (0 : ι → ℂ) ≠ 1 from zero_ne_one))
    filter_upwards [h,stable,hdim] with r hr hs hi
    rw [← equation_rank_transfer]
    exact hi _ (fun x z hz => hs z hz x) hr.close

theorem positive_section {κ : Type} [Fintype κ] (F : Set (κ → ℤ))
    (φ : (κ → ℚ) →ₗ[ℚ] ℚ) (hdim : 2 ≤ finrank ℚ (equationSpace ℚ F))
    (h : finrank ℚ (equationSpace ℚ F ⊓ LinearMap.ker φ : Submodule ℚ (κ → ℚ)) <
      finrank ℚ (equationSpace ℚ F)) :
    let V := equationSpace ℚ F ⊓ LinearMap.ker φ
    0 < finrank ℚ V ∧ finrank ℚ V + 1 = finrank ℤ (integralSolutions F) := by
  intro V
  have he : finrank ℚ V + 1 = finrank ℚ (equationSpace ℚ F) := one_section _ φ h
  exact ⟨by omega, he.trans (rational_equation_rank F)⟩

end Q484.Main

