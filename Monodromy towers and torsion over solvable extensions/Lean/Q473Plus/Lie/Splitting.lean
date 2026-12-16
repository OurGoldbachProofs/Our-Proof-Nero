import Mathlib

namespace Q473Plus.Lie

open LinearMap

/-- Apply to the degree-one and degree-two differentials after Whitehead II. -/
theorem split_cochains {K X Y Z : Type*} [Field K]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module K X] [Module K Y] [Module K Z]
    (D : X →ₗ[K] Y) (E : Y →ₗ[K] Z) (exactness : range D = ker E) :
    ∃ (P : Y →ₗ[K] X) (Q : Z →ₗ[K] Y), D.comp P + Q.comp E = LinearMap.id := by
  obtain ⟨s, hs⟩ := D.rangeRestrict.exists_rightInverse_of_surjective
    (by
      apply LinearMap.range_eq_top.mpr
      rintro ⟨_, x, rfl⟩
      exact ⟨x, rfl⟩)
  obtain ⟨t, ht⟩ := E.rangeRestrict.exists_rightInverse_of_surjective
    (by
      apply LinearMap.range_eq_top.mpr
      rintro ⟨_, x, rfl⟩
      exact ⟨x, rfl⟩)
  obtain ⟨r, hr⟩ := (range E).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (range E).subtype_injective)
  let Q := t.comp r
  have hQ (x : Y) : E (Q (E x)) = E x := by
    have h := LinearMap.congr_fun hr (E.rangeRestrict x)
    change r (E x) = E.rangeRestrict x at h
    change E (t (r (E x))) = E x
    rw [h]
    exact congrArg Subtype.val (LinearMap.congr_fun ht (E.rangeRestrict x))
  let A : Y →ₗ[K] Y := LinearMap.id - Q.comp E
  have ha (x : Y) : A x ∈ range D := by
    rw [exactness, LinearMap.mem_ker]
    change E (x - Q (E x)) = 0
    rw [map_sub, hQ, sub_self]
  refine ⟨s.comp (A.codRestrict (range D) ha), Q, ?_⟩
  ext x
  have h := congrArg Subtype.val (LinearMap.congr_fun hs (A.codRestrict (range D) ha x))
  change D (s (A.codRestrict (range D) ha x)) = x - Q (E x) at h
  change D (s (A.codRestrict (range D) ha x)) + Q (E x) = x
  rw [h, sub_add_cancel]

end Q473Plus.Lie
