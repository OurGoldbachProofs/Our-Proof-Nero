import Q484.Crystal.TraceChartCotangent

namespace Q484.Crystal
universe u
set_option maxHeartbeats 1200000

theorem trace_local_cotangent {k : Type*} [Field k] {D : Type u} [CommRing D] [Algebra k D]
    (E : WeierstrassCurve.Affine k) (η : D →ₐ[k] k)
    (x z : D) (hx : η x = 0) (hz : η z = 0)
    (u : D) (hu : η u ≠ 0) (eq : u * pdInfinityEq E x z = 0)
    (a b : D) (ha : η a ≠ 0) (lin : a*x + b*z ∈ (RingHom.ker η)^2)
    (gen : ∀ r : D, η r = 0 → ∃ s c d : D, η s ≠ 0 ∧ s*r = c*x + d*z) :
    RingHom.ker η = (RingHom.ker η)^2 := by
  apply trace_chart_cotangent E η (η a) ha
  intro T _ _ I h v hv
  have vanish (s t : T) (hs : s ∈ I) (ht : t ∈ I) : s*t = 0 := by
    have p : s*t ∈ I^2 := by rw [pow_two]; exact Ideal.mul_mem_mul hs ht
    rw [h] at p
    exact p
  have mem (r : D) (hr : η r = 0) : v r ∈ I := by
    simpa only [hr,map_zero,sub_zero] using hv r
  have scale (s : D) (t : T) (ht : t ∈ I) : v s * t = algebraMap k T (η s) * t := by
    apply sub_eq_zero.mp
    rw [← sub_mul]
    exact vanish _ _ (hv s) ht
  have kill (s r : D) (hs : η s ≠ 0) (hr : η r = 0) (prod : v (s*r) = 0) : v r = 0 := by
    rw [map_mul,scale s _ (mem r hr)] at prod
    exact ((isUnit_iff_ne_zero.mpr hs).map (algebraMap k T)).mul_left_cancel
      (prod.trans (mul_zero _).symm)
  refine ⟨v x,v z,v b,mem x hx,mem z hz,?_,?_,?_⟩
  · have e := kill u (pdInfinityEq E x z) hu (by simp [pdInfinityEq,hx,hz])
      (by rw [eq,map_zero])
    simpa only [pdInfinityEq,map_add,map_sub,map_mul,map_pow,v.commutes] using e
  · have hle : RingHom.ker η ≤ Ideal.comap v.toRingHom I := fun r hr => mem r hr
    have e : v (a*x + b*z) ∈ I^2 := by
      have hm := Ideal.map_le_iff_le_comap.mpr hle
      have hs := Ideal.mem_map_of_mem v.toRingHom lin
      rw [Ideal.map_pow] at hs
      rw [pow_two] at hs ⊢
      exact Ideal.mul_mono hm hm hs
    rw [h] at e
    change v (a*x + b*z) = 0 at e
    rw [map_add,map_mul,map_mul,scale a _ (mem x hx)] at e
    exact e
  · intro h₁ h₂
    apply AlgHom.ext
    intro r
    have hr : η (r - algebraMap k D (η r)) = 0 := by simp
    obtain ⟨s,c,d,hs,H⟩ := gen _ hr
    have E' := kill s _ hs hr (by simp [H,h₁,h₂])
    rw [map_sub,v.commutes] at E'
    exact sub_eq_zero.mp E'

end Q484.Crystal


