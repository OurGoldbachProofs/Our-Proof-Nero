import Q473Plus.Volume.Hyperplane

namespace Q473Plus.Volume.MemberRestriction

variable {K W H : Type} [AddCommGroup K] [Module ℂ K]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]

/-- In a rational trivialization using the defining section of a fixed member,
multiplication is inclusion. Restriction is tested in the affine quotients. -/
noncomputable def ofLocalQuotients
    {I : Type} {R : I → Type} [∀ i, CommRing (R i)]
    (a : ∀ i, R i) (A B : Submodule ℂ K) (h : A ≤ B)
    (coeff : ∀ i, B → R i)
    (lower : ∀ x : B, (∀ i, a i ∣ coeff i x) → x.val ∈ A)
    (res : B →ₗ[ℂ] W) (cmp : W →ₗ[ℂ] H) (inj : Function.Injective cmp)
    (ev : ∀ i, W → R i ⧸ Ideal.span {a i})
    (evZero : ∀ i, ev i 0 = 0)
    (localRes : ∀ x i, ev i (res x) = Ideal.Quotient.mk _ (coeff i x)) :
    MemberRestriction A B where
  W := W
  Ample := H
  multiply := Submodule.inclusion h
  restrict := res
  compare := cmp
  regular := Submodule.inclusion_injective h
  exactness := by
    intro x hx
    have hz := LinearMap.mem_ker.mp hx
    refine ⟨⟨x.val, lower x ?_⟩, rfl⟩
    intro i
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← localRes, hz, evZero]
  avoid := inj

end Q473Plus.Volume.MemberRestriction
