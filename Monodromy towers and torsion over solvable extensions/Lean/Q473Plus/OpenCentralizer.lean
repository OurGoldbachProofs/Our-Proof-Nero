import Q473Plus.ScalarCriterion

namespace Q473Plus

variable {R V G : Type*} [CommRing R] [IsDomain R] [CharZero R] [AddCommGroup V]
    [Module R V] [Module.IsTorsionFree R V] [Group G]

theorem scalar_of_finite_index (B : V →ₗ[R] V →ₗ[R] R)
    (alt : ∀ x, B x x = 0) (w v : V) (hw : B w v = 1) (f : V →ₗ[R] V)
    (ρ : G →* V ≃ₗ[R] V)
    (full : ∀ x, ∃ g, ∀ y, ρ g y = y + B y x • x)
    (H : Subgroup G) (finite : H.index ≠ 0)
    (comm : ∀ g ∈ H, ∀ y, f (ρ g y) = ρ g (f y)) :
    ∃ a : R, ∀ x, f x = a • x := by
  apply scalar_of_transvections B alt w v hw f
  intro x
  obtain ⟨g,hg⟩ := full x
  obtain ⟨m,hm,_,hp⟩ := Subgroup.exists_pow_mem_of_index_ne_zero finite g
  have power (n : ℕ) (y : V) : ρ (g^n) y = y + ((n : R) * B y x) • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',map_mul,LinearEquiv.mul_apply,ih,hg]
      simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,alt,
        smul_zero,add_zero,Nat.cast_succ,add_mul,one_mul,add_smul,add_assoc]
  refine ⟨(m : R),Nat.cast_ne_zero.mpr (by omega),fun y => ?_⟩
  rw [← power,← power,comm _ hp]

end Q473Plus
