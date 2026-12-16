import Q484.Local.SeparateSections

namespace Q484.Crystal

variable {k R : Type*} [Field k] [IsAlgClosed k] [CommRing R] [IsDomain R]
  [Algebra k R] [Algebra.FiniteType k R]

/-- The transcendental coordinate avoids any finite list of values, even
on the principal open cut out by a prescribed nonzero section. -/
theorem chart_avoid_values (z : R) (hz : Transcendental k z)
    (r : R) (hr : r ≠ 0) (s : Finset k) :
    ∃ ev : R →ₐ[k] k, ev r ≠ 0 ∧ ev z ∉ s := by
  classical
  by_contra! h
  have nz : r * ∏ a ∈ s, (z - algebraMap k R a) ≠ 0 := by
    refine mul_ne_zero hr (Finset.prod_ne_zero_iff.mpr ?_)
    intro a _
    apply sub_ne_zero.mpr
    intro he
    apply hz
    rw [he]
    exact isAlgebraic_algebraMap a
  apply nz
  apply Q484.Local.separateSections (K := k)
  intro ev
  rw [map_zero, map_mul, map_prod]
  by_cases he : ev r = 0
  · rw [he, zero_mul]
  have hv := h ev he
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero hv
  rw [map_sub, AlgHom.commutes]
  exact sub_self (ev z)

theorem chart_points_infinite (z : R) (hz : Transcendental k z) :
    Infinite (R →ₐ[k] k) := by
  classical
  constructor
  intro h
  let := Fintype.ofFinite (R →ₐ[k] k)
  obtain ⟨ev,_,hne⟩ := chart_avoid_values z hz 1 one_ne_zero
    (Finset.univ.image (fun f : R →ₐ[k] k => f z))
  exact hne (Finset.mem_image.mpr ⟨ev,Finset.mem_univ _,rfl⟩)

end Q484.Crystal
