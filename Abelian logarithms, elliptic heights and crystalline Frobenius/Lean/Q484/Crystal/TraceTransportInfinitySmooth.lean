import Q484.Crystal.TraceTransportNewton

namespace Q484.Crystal
open WeierstrassCurve

set_option maxHeartbeats 900000 in
private theorem trace_transport_inf_field {k : Type*} [Field k]
    (W : WeierstrassCurve.Affine k) [W.IsElliptic] (x z : k)
    (he : pdInfinityEq W x z = 0) (hx : pdInfinityFx W x z = 0)
    (hz : pdInfinityFz W x z = 0) : False := by
  simp only [pdInfinityEq,pdInfinityFx,pdInfinityFz,Algebra.algebraMap_self_apply] at he hx hz
  by_cases hn : z = 0
  · subst z
    have h : x = 0 := by simpa using he
    simp [h] at hz
  have ha : W.Equation (x/z) (1/z) := by
    rw [Affine.equation_iff']
    field_simp
    linear_combination he
  have hs := ((W.nonsingular_iff' _ _).mp (W.equation_iff_nonsingular.mp ha)).2
  rcases hs with h | h
  · apply h
    field_simp
    linear_combination hx
  · apply h
    have hy : z*(2+W.a₁*x+W.a₃*z) = 0 := by
      linear_combination 3*he - x*hx - z*hz
    have hy' := (mul_eq_zero.mp hy).resolve_left hn
    field_simp
    linear_combination hy'

variable {A : Type*} [CommRing A]

theorem trace_transport_inf_smooth (W : WeierstrassCurve.Affine A) [W.IsElliptic]
    (x z : A) (he : pdInfinityEq W x z = 0) :
    IsCoprime (pdInfinityFx W x z) (pdInfinityFz W x z) := by
  suffices (1 : A) ∈ Ideal.span ({pdInfinityFx W x z,pdInfinityFz W x z} : Set A) from
    Ideal.mem_span_pair.mp this
  by_contra hn
  obtain ⟨I,hI,hle⟩ := Ideal.exists_le_maximal
    (Ideal.span ({pdInfinityFx W x z,pdInfinityFz W x z} : Set A))
    (fun ht => hn (by rw [ht]; trivial))
  let _ := Ideal.Quotient.field I
  let f := Ideal.Quotient.mk I
  have hx : f (pdInfinityFx W x z) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (hle (Ideal.subset_span (by simp)))
  have hz : f (pdInfinityFz W x z) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (hle (Ideal.subset_span (by simp)))
  apply trace_transport_inf_field (W.map f) (f x) (f z)
  · simpa only [pdInfinityEq,Algebra.algebraMap_self_apply,map_add,map_mul,map_sub,map_pow,
      map_zero,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆] using congrArg f he
  · simpa only [pdInfinityFx,Algebra.algebraMap_self_apply,map_sub,map_mul,map_pow,
      map_ofNat,Affine.map,map_a₁,map_a₂,map_a₄] using hx
  · simpa only [pdInfinityFz,Algebra.algebraMap_self_apply,map_add,map_mul,map_sub,map_pow,
      map_one,map_ofNat,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆] using hz

theorem trace_transport_newton_inf_pow_full (I : Ideal A) (nil : ∀ z ∈ I, IsNilpotent z)
    (W W' : WeierstrassCurve.Affine A) [W.IsElliptic]
    (q : ℕ) (g : A →+* A ⧸ I) (hg : ∀ a, g a = Ideal.Quotient.mk I (a^q))
    (hw : W'.map (Ideal.Quotient.mk I) = W.map g)
    (a b : A) (eq : pdInfinityEq W a b = 0) :
    ∃ x z : A, Ideal.Quotient.mk I x = Ideal.Quotient.mk I (a^q) ∧
      Ideal.Quotient.mk I z = Ideal.Quotient.mk I (b^q) ∧ pdInfinityEq W' x z = 0 := by
  have h : pdInfinityEq (W.map g) (g a) (g b) = 0 := by
    simpa only [pdInfinityEq,Algebra.algebraMap_self_apply,map_add,map_mul,map_sub,map_pow,
      map_zero,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆] using congrArg g eq
  have hs := trace_transport_inf_smooth (W.map g) _ _ h
  rw [← hw,hg a,hg b] at h hs
  apply trace_transport_newton_inf I nil
  · apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [pdInfinityEq,Algebra.algebraMap_self_apply,map_add,map_mul,map_sub,map_pow,
      Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆] using h
  · simpa only [pdInfinityFx,pdInfinityFz,Algebra.algebraMap_self_apply,map_add,map_mul,
      map_sub,map_pow,map_one,map_ofNat,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆] using hs

end Q484.Crystal
