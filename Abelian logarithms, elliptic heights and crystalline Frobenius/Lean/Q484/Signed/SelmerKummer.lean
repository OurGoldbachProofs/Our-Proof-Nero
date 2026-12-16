import Q484.Signed.Selmer

namespace Q484.Signed
open Module

/-- The dual Kummer sequence after rationalization, and the map dual to
restriction on the localized signed component. The length is the dimension
of that component, so equality forces the augmentation action to vanish. -/
theorem selmer_kummer_equality {K V W U H : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    (T : V →ₗ[K] V) (restrictionDual : (V ⧸ LinearMap.range T) →ₗ[K] W)
    (hs : Function.Surjective restrictionDual)
    (i : U →ₗ[K] W) (j : W →ₗ[K] H) (hi : Function.Injective i)
    (hex : Function.Exact i j) (hj : Function.Surjective j)
    (horder : finrank K V = finrank K H) :
    finrank K U = 0 ∧ Function.Bijective restrictionDual ∧
    Function.Bijective ((LinearMap.range T).mkQ.comp (LinearMap.ker T).subtype) := by
  have hek : LinearMap.ker j = LinearMap.range i := by
    ext w
    exact hex w
  have hk := j.finrank_range_add_finrank_ker
  rw [hek, LinearMap.range_eq_top.mpr hj, finrank_top, LinearMap.finrank_range_of_inj hi] at hk
  obtain ⟨h₁,h₂⟩ := selmer_dual_bound T restrictionDual hs _ _ hk.symm
  have hu : finrank K U = 0 := by omega
  have hv : finrank K (V ⧸ LinearMap.range T) = finrank K V := by omega
  have hw : finrank K (V ⧸ LinearMap.range T) = finrank K W := by omega
  exact ⟨hu, ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hw).mpr hs, hs⟩,
    signed_kernel_to_quotient T hv⟩

end Q484.Signed
