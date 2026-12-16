import Q484.Crystal.TraceTransportNewton

namespace Q484.Crystal

variable {A B : Type*} [CommRing A] [CommRing B]

theorem trace_transport_open_iff (W : WeierstrassCurve.Affine A)
    (x y z : A) (h : y*z = 1) :
    W.Equation x y ↔ pdInfinityEq W (x*z) z = 0 := by
  rw [WeierstrassCurve.Affine.equation_iff']
  simp only [pdInfinityEq,Algebra.algebraMap_self_apply]
  constructor
  · intro he
    linear_combination z^3*he -
      (z*(1+y*z) + W.a₁*x*z^2 + W.a₃*z^2)*h
  · intro he
    have e : z^3*(y^2+W.a₁*x*y+W.a₃*y-(x^3+W.a₂*x^2+W.a₄*x+W.a₆)) = 0 := by
      linear_combination he + (z*(1+y*z) + W.a₁*x*z^2 + W.a₃*z^2)*h
    have e' := congrArg (fun a : A => y^3*a) e
    simpa only [← mul_assoc,← mul_pow,h,one_pow,one_mul,mul_zero] using e'

theorem trace_transport_open_reverse (W : WeierstrassCurve.Affine A)
    (t z y : A) (h : z*y = 1) :
    pdInfinityEq W t z = 0 ↔ W.Equation (t*y) y := by
  have hy : y*z = 1 := (mul_comm _ _).trans h
  rw [trace_transport_open_iff W _ _ _ hy,mul_assoc t,hy,mul_one]

theorem trace_transport_open_map (f : A →+* B) (W : WeierstrassCurve.Affine A)
    (x y z : A) (h : y*z = 1) (he : W.Equation x y) :
    f y * f z = 1 ∧ f (x*z) = f x * f z ∧
    pdInfinityEq (W.map f) (f (x*z)) (f z) = 0 := by
  refine ⟨by rw [← map_mul,h,map_one],map_mul f _ _,?_⟩
  simpa only [pdInfinityEq,Algebra.algebraMap_self_apply,map_add,map_sub,map_mul,map_pow,
    map_zero,WeierstrassCurve.Affine.map,WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃,WeierstrassCurve.map_a₄,WeierstrassCurve.map_a₆] using
    congrArg f ((trace_transport_open_iff W _ _ _ h).mp he)

theorem trace_transport_open_lift (I : Ideal A) (nil : ∀ r ∈ I, IsNilpotent r)
    (y : A) (w : A ⧸ I) (h : Ideal.Quotient.mk I y * w = 1) :
    ∃ z : A, y*z = 1 ∧ Ideal.Quotient.mk I z = w := by
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective w
  have hm : y*v-1 ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,map_one,map_mul,h,sub_self]
  have hu : IsUnit (y*v) := by
    convert (nil _ hm).isUnit_add_left_of_commute isUnit_one (Commute.all _ _) using 1
    ring
  obtain ⟨u,hu⟩ := hu
  have hz : y*(v*↑u⁻¹) = 1 := by rw [← mul_assoc,← hu,Units.mul_inv]
  refine ⟨_,hz,?_⟩
  have hr := congrArg (Ideal.Quotient.mk I) hz
  rw [map_mul,map_one] at hr
  linear_combination Ideal.Quotient.mk I v * hr - Ideal.Quotient.mk I (v*↑u⁻¹) * h

theorem trace_transport_open_diff (x y z x' y' z' : A) (h : y*z = 1) (h' : y'*z' = 1) :
    z'-z = -(y'-y)*z*z' ∧ x'*z'-x*z = ((x'-x)-x*z*(y'-y))*z' := by
  constructor
  · linear_combination z*h' - z'*h
  · linear_combination x*z*h' - x*z'*h

theorem trace_transport_open_pow (I : Ideal A) (nil : ∀ r ∈ I, IsNilpotent r)
    (W : WeierstrassCurve.Affine A) (q : ℕ) (x y z X Y : A)
    (h : y*z = 1) (he : W.Equation X Y)
    (hx : Ideal.Quotient.mk I X = Ideal.Quotient.mk I (x^q))
    (hy : Ideal.Quotient.mk I Y = Ideal.Quotient.mk I (y^q)) :
    ∃ Z : A, Y*Z = 1 ∧ pdInfinityEq W (X*Z) Z = 0 ∧
      Ideal.Quotient.mk I (X*Z) = Ideal.Quotient.mk I ((x*z)^q) ∧
      Ideal.Quotient.mk I Z = Ideal.Quotient.mk I (z^q) := by
  have hr : Ideal.Quotient.mk I Y * Ideal.Quotient.mk I (z^q) = 1 := by
    rw [hy,← map_mul,← mul_pow,h,one_pow,map_one]
  obtain ⟨Z,hZ,hz⟩ := trace_transport_open_lift I nil Y _ hr
  refine ⟨Z,hZ,(trace_transport_open_iff W _ _ _ hZ).mp he,?_,hz⟩
  rw [map_mul,hx,hz,← map_mul,mul_pow]

end Q484.Crystal

