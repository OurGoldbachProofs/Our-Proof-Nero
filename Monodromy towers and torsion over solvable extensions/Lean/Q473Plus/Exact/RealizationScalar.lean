import Q473Plus.IntegralScalar

namespace Q473Plus.Exact.Words

theorem geometric_scalar {G E V F : Type*} [Group G] [Ring E] [CommRing F] [IsDomain F] [CharZero F]
    [AddCommGroup V] [Module F V] [Module.Free F V] [Module.Finite F V]
    (B : V →ₗ[F] V →ₗ[F] F) (alt : ∀ x, B x x = 0)
    (w v : V) (hw : B w v = 1)
    (ρ : G →* V ≃ₗ[F] V)
    (full : ∀ e : V ≃ₗ[F] V, (∀ x y, B (e x) (e y) = B x y) → ∃ g, ρ g = e)
    (act : E →+* Module.End F V) (faithful : Function.Injective act)
    (descend : ∀ f, ∃ H : Subgroup G, H.index ≠ 0 ∧
      ∀ g ∈ H, ∀ y, act f (ρ g y) = ρ g (act f y))
    (integral : ∀ f, ∃ t d : ℤ, LinearMap.trace F V (act f) = t ∧
      LinearMap.det (act f) = d) (f : E) : ∃ z : ℤ, f = z := by
  obtain ⟨H,fin,comm⟩ := descend f
  obtain ⟨a,ha⟩ := centralizer_full B alt w v hw (act f) ρ full H fin comm
  have eq : act f = a • (LinearMap.id : Module.End F V) := LinearMap.ext ha
  have hv : v ≠ 0 := by intro e; simp [e] at hw
  letI : Nontrivial V := ⟨v,0,hv⟩
  have hn : 0 < Module.finrank F V := Module.finrank_pos
  obtain ⟨t,d,tr,det⟩ := integral f
  rw [eq,map_smul,LinearMap.trace_id,smul_eq_mul,mul_comm] at tr
  rw [eq,LinearMap.det_smul,LinearMap.det_id,mul_one] at det
  let i := algebraMap F (FractionRing F)
  have inj : Function.Injective i := IsFractionRing.injective F (FractionRing F)
  have ht := congrArg i tr
  have hd := congrArg i det
  rw [map_mul,map_natCast,map_intCast] at ht
  rw [map_pow,map_intCast] at hd
  obtain ⟨z,hz⟩ := integral_scalar_of_trace_degree (i a) _ hn.ne' t d ht hd
  have az : a = z := inj (by rw [map_intCast,hz])
  refine ⟨z,faithful ?_⟩
  rw [eq,az,map_intCast]
  ext x
  simp [Int.cast_smul_eq_zsmul]

end Q473Plus.Exact.Words
