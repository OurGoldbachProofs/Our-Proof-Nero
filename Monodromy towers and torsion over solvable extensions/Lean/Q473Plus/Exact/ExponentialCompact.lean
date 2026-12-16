import Mathlib

namespace Q473Plus.Exact
open NormedSpace
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [Module ℤ_[p] A]
    [ContinuousSMul ℤ_[p] A] [TotallyDisconnectedSpace Aˣ]

theorem exponentialCompact (M : Submodule ℤ_[p] A) (fg : M.FG)
    (small : ∀ x ∈ M, x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (U : Subgroup Aˣ) (mem : ∀ g : Aˣ, g ∈ U ↔ ∃ x ∈ M, exp x = g.val) :
    CompactSpace U ∧ ZeroDimensionalSpace U := by
  have eq : Units.val '' (U : Set Aˣ) = exp '' (M : Set A) := by
    ext y
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact (mem g).mp hg
    · rintro ⟨x,hx,rfl⟩
      have inv (z : A) (hz : z ∈ M) : exp z * exp (-z) = 1 := by
        rw [← exp_add_of_commute_of_mem_ball (Commute.refl z).neg_right
          (small z hz) (small _ (M.neg_mem hz)),add_neg_cancel,exp_zero]
      let g : Aˣ := ⟨exp x,exp (-x),inv x hx,by simpa using inv _ (M.neg_mem hx)⟩
      exact ⟨g,(mem g).mpr ⟨x,hx,rfl⟩,rfl⟩
  have h : IsCompact (U : Set Aˣ) := by
    rw [Units.isOpenEmbedding_val.isEmbedding.isCompact_iff,eq]
    have ct : ContinuousOn (exp : A → A)
        (Metric.eball (0 : A) (expSeries ℚ_[p] A).radius) := continuousOn_exp
    exact (Submodule.isCompact_of_fg fg).image_of_continuousOn
      (ct.mono (fun x hx => small x hx))
  letI : CompactSpace U := isCompact_iff_compactSpace.mp h
  exact ⟨this,inferInstance⟩

end Q473Plus.Exact
