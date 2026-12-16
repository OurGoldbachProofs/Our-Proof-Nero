import Q484.Crystal.TraceKernelCotangent
import Q484.Crystal.PDInfinity

namespace Q484.Crystal
universe u
set_option maxHeartbeats 900000

theorem trace_square_zero_chart {k T : Type*} [Field k] [CommRing T] [Algebra k T]
    (E : WeierstrassCurve.Affine k) (I : Ideal T) (h : I^2 = ⊥)
    (x z : T) (hx : x ∈ I) (hz : z ∈ I) (eq : pdInfinityEq E x z = 0)
    (a : k) (ha : a ≠ 0) (b : T) (linear : algebraMap k T a * x + b * z = 0) :
    x = 0 ∧ z = 0 := by
  have vanish (s t : T) (hs : s ∈ I) (ht : t ∈ I) : s*t = 0 := by
    have v : s*t ∈ I^2 := by rw [pow_two]; exact Ideal.mul_mem_mul hs ht
    rw [h] at v
    exact v
  have xx : x^2 = 0 := by rw [pow_two]; exact vanish _ _ hx hx
  have zz : z^2 = 0 := by rw [pow_two]; exact vanish _ _ hz hz
  have xz := vanish _ _ hx hz
  have ez : z = 0 := by
    simpa only [pdInfinityEq,mul_assoc,xz,pow_succ x 2,pow_succ z 2,xx,zz,
      zero_mul,mul_zero,add_zero,sub_zero] using eq
  rw [ez,mul_zero,add_zero] at linear
  exact ⟨((isUnit_iff_ne_zero.mpr ha).map (algebraMap k T)).mul_left_cancel
    (linear.trans (mul_zero _).symm),ez⟩

theorem trace_chart_cotangent {k : Type*} [Field k] {D : Type u} [CommRing D] [Algebra k D]
    (E : WeierstrassCurve.Affine k) (η : D →ₐ[k] k)
    (a : k) (ha : a ≠ 0)
    (chart : ∀ (T : Type u) [CommRing T] [Algebra k T] (I : Ideal T), I^2 = ⊥ →
      ∀ v : D →ₐ[k] T, (∀ r, v r - algebraMap k T (η r) ∈ I) →
      ∃ x z b : T, x ∈ I ∧ z ∈ I ∧ pdInfinityEq E x z = 0 ∧
        algebraMap k T a * x + b * z = 0 ∧
        (x = 0 → z = 0 → v = (Algebra.ofId k T).comp η)) :
    RingHom.ker η = (RingHom.ker η)^2 := by
  apply trace_kernel_cotangent η
  intro T _ _ I h v hv
  obtain ⟨x,z,b,hx,hz,eq,linear,det⟩ := chart T I h v hv
  obtain ⟨ex,ez⟩ := trace_square_zero_chart E I h x z hx hz eq a ha b linear
  exact det ex ez

end Q484.Crystal

