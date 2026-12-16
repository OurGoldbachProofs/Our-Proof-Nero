import Q484.Crystal.PDInfinityRing

namespace Q484.Crystal
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (V : WeierstrassCurve.Affine R)

theorem pdInfinity_cover (x z : A) (h : pdInfinityEq V x z = 0) :
    IsCoprime z (pdInfinityFz V x z) := by
  let a := algebraMap R A V.a₁
  let b := algebraMap R A V.a₂
  let c := algebraMap R A V.a₃
  let e := algebraMap R A V.a₄
  let f := algebraMap R A V.a₆
  have hx : x^3 = z*(1 + a*x + c*z - b*x^2 - e*x*z - f*z^2) := by
    unfold pdInfinityEq at h
    dsimp [a,b,c,e,f]
    linear_combination -h
  let I := Ideal.span ({z} : Set A)
  let q := Ideal.Quotient.mk I
  have hz : q z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  have hn : (q x)^3 = 0 := by rw [← map_pow,hx,map_mul,hz,zero_mul]
  let t := 1 - a*x + (a^2+b)*x^2
  have ht : q (1 - t * pdInfinityFz V x z) = 0 := by
    change q (1 - t * (1 + a*x + 2*c*z - b*x^2 - 2*e*x*z - 3*f*z^2)) = 0
    simp only [t,map_sub,map_one,map_add,map_pow,map_mul,hz,mul_zero,add_zero,sub_zero]
    linear_combination (-(q a)^3 - 2*q a*q b + ((q a)^2+q b)*q b*q x) * hn
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp
    (show 1 - t * pdInfinityFz V x z ∈ I from Ideal.Quotient.eq_zero_iff_mem.mp ht)
  exact ⟨r,t,by rw [mul_comm r,← hr,sub_add_cancel]⟩

end Q484.Crystal
