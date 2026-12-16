import Q473Plus.Surface.OperatorSpace

namespace Q473Plus.Surface
open NormedSpace
variable {p : ℕ} [Fact p.Prime]

theorem exp_square {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A] [CompleteSpace A]
    [Module ℤ_[p] A] (q : ℤ_[p]) (hq : 2*q = 1)
    (M : Submodule ℤ_[p] A)
    (small : ∀ x ∈ M, x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (U : Subgroup Aˣ) (mem : ∀ g : Aˣ, g ∈ U ↔ ∃ x ∈ M, exp x = g.val)
    (g : Aˣ) (hg : g ∈ U) : ∃ u ∈ U, u^2 = g := by
  obtain ⟨x,hx,ex⟩ := (mem g).mp hg
  have sm := small _ (M.smul_mem q hx)
  obtain ⟨u,hu⟩ := isUnit_exp_of_mem_ball sm
  refine ⟨u,(mem u).mpr ⟨_,M.smul_mem q hx,hu.symm⟩,?_⟩
  apply Units.ext
  have h : q • x + q • x = x := by
    rw [← add_smul,← two_mul,hq,one_smul]
  rw [pow_two,Units.val_mul,hu,← exp_add_of_commute_of_mem_ball (Commute.refl _) sm sm,h,ex]

theorem square_central_join {G : Type*} [Group G] (U Z : Subgroup G)
    (central : Z ≤ Subgroup.center G)
    (su : ∀ g ∈ U, ∃ u ∈ U, u^2 = g) (sz : ∀ g ∈ Z, ∃ z ∈ Z, z^2 = g)
    (g : G) (hg : g ∈ U ⊔ Z) : ∃ u ∈ U ⊔ Z, u^2 = g := by
  letI : Z.Normal := ⟨by
    intro z hz x
    rw [Subgroup.mem_center_iff.mp (central hz) x,mul_inv_cancel_right]
    exact hz⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg
  obtain ⟨u,hu,rfl⟩ := su a ha
  obtain ⟨z,hz,rfl⟩ := sz b hb
  have comm : Commute u z := Subgroup.mem_center_iff.mp (central hz) u
  exact ⟨u*z,Subgroup.mul_mem _ ((show U ≤ U ⊔ Z from le_sup_left) hu)
    ((show Z ≤ U ⊔ Z from le_sup_right) hz), comm.mul_pow 2⟩

end Q473Plus.Surface

