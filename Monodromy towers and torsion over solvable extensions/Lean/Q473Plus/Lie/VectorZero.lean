import Q473Plus.Lie.Covariant
namespace Q473Plus.Lie

theorem vector_zero {K V W U : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
    (B : V →ₗ[K] V →ₗ[K] W) (L : V →ₗ[K] W) (A : V →ₗ[K] V) (T : W →ₗ[K] W)
    (cov : ∀ z, B (A z) z + B z (A z) - L (A z) = T (B z z - L z))
    (f : V →ₗ[K] U) (hf : ∀ z, B z z = L z → f z = 0)
    (z : V) (hz : B z z = L z) : f (A z) = 0 := by
  let b := fun g : W →ₗ[K] K => LinearMap.mk₂ K (fun x y => g (B x y))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  let l := fun g : W →ₗ[K] K => g.comp L
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro u
  refine covariant_zero b l A ?_ (u.comp f) ?_ z ?_
  · intro g
    refine ⟨g.comp T,fun x => ?_⟩
    change g (B (A x) x) + g (B x (A x)) - g (L (A x)) = g (T (B x x)) - g (T (L x))
    simpa only [map_add,map_sub] using congrArg g (cov x)
  · intro x hx
    have eq : B x x - L x = 0 := by
      apply (Module.forall_dual_apply_eq_zero_iff K _).mp
      intro g
      rw [map_sub,sub_eq_zero]
      exact hx g
    rw [LinearMap.comp_apply,hf x (sub_eq_zero.mp eq),map_zero]
  · intro g
    change g (B z z) = g (L z)
    rw [hz]

end Q473Plus.Lie
