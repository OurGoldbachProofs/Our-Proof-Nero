import Q484.Crystal.TraceTransportNewton

namespace Q484.Crystal

variable {A : Type*} [CommRing A]

theorem trace_transport_plane_split (fx fy a b dx dy : A) (bez : a*fx+b*fy = 1) :
    fy*(b*dx-a*dy)+a*(fx*dx+fy*dy) = dx ∧
    (-fx)*(b*dx-a*dy)+b*(fx*dx+fy*dy) = dy := by
  constructor
  · linear_combination dx * bez
  · linear_combination dy * bez

variable (I : Ideal A)

theorem trace_transport_implicit_unique (nil : ∀ z ∈ I, IsNilpotent z)
    (G H : A → A) (base : G 0 ∈ I) (unit : ∀ t ∈ I, IsUnit (H t))
    (expansion : ∀ t s : A, ∃ w : A, G (t+s) = G t + H t*s + s^2*w) :
    ∃! t : A, t ∈ I ∧ G t = 0 := by
  obtain ⟨t,ht,gt⟩ := pdImplicit nil G H base unit expansion
  refine ⟨t,⟨ht,gt⟩,?_⟩
  rintro u ⟨hu,gu⟩
  obtain ⟨w,hw⟩ := expansion t (u-t)
  rw [show t+(u-t) = u by ring,gu,gt] at hw
  have h := (nil _ (I.mul_mem_right w (I.sub_mem hu ht))).isUnit_add_left_of_commute
    (unit t ht) (Commute.all _ _)
  apply sub_eq_zero.mp
  apply h.mul_left_cancel
  rw [mul_zero]
  linear_combination -hw

theorem trace_transport_plane_general (nil : ∀ z ∈ I, IsNilpotent z)
    (F D E : A → A → A) (x y a b s : A)
    (base : F x y = 0) (bez : a*D x y+b*E x y = 1) (hs : s ∈ I)
    (congr : ∀ u v, Ideal.Quotient.mk I u = Ideal.Quotient.mk I x →
      Ideal.Quotient.mk I v = Ideal.Quotient.mk I y →
      Ideal.Quotient.mk I (D u v) = Ideal.Quotient.mk I (D x y) ∧
      Ideal.Quotient.mk I (E u v) = Ideal.Quotient.mk I (E x y))
    (taylor : ∀ u v c d t : A, ∃ w : A,
      F (u+c*t) (v+d*t) = F u v + (c*D u v+d*E u v)*t + t^2*w) :
    ∃! r : A, r ∈ I ∧ F (x+E x y*s+a*r) (y+(-D x y)*s+b*r) = 0 := by
  refine trace_transport_implicit_unique I nil
    (fun r => F (x+E x y*s+a*r) (y+(-D x y)*s+b*r))
    (fun r => a*D (x+E x y*s+a*r) (y+(-D x y)*s+b*r) +
      b*E (x+E x y*s+a*r) (y+(-D x y)*s+b*r)) ?_ ?_ ?_
  · obtain ⟨w,hw⟩ := taylor x y (E x y) (-D x y) s
    rw [mul_zero,mul_zero,add_zero,add_zero,hw,base,zero_add,pow_two]
    exact I.add_mem (I.mul_mem_left _ hs) (I.mul_mem_right w (I.mul_mem_left s hs))
  · intro r hr
    have red (z u v : A) : Ideal.Quotient.mk I (z+u*s+v*r) = Ideal.Quotient.mk I z := by
      simp only [map_add,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr hs,
        Ideal.Quotient.eq_zero_iff_mem.mpr hr,mul_zero,add_zero]
    obtain ⟨hd,he⟩ := congr _ _ (red x (E x y) a) (red y (-D x y) b)
    have hm : a*D (x+E x y*s+a*r) (y+(-D x y)*s+b*r) +
        b*E (x+E x y*s+a*r) (y+(-D x y)*s+b*r) - 1 ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub,map_add,map_mul,map_mul,hd,he,← map_mul,← map_mul,← map_add,bez,sub_self]
    convert (nil _ hm).isUnit_add_left_of_commute isUnit_one (Commute.all _ _) using 1
    ring
  · intro r t
    rw [mul_add a,mul_add b,← add_assoc (x+E x y*s),← add_assoc (y+(-D x y)*s)]
    exact taylor _ _ _ _ _

theorem trace_transport_plane (nil : ∀ z ∈ I, IsNilpotent z)
    (W : WeierstrassCurve.Affine A) (x y a b s : A) (base : W.Equation x y)
    (bez : a*(W.a₁*y-(3*x^2+2*W.a₂*x+W.a₄))+b*(2*y+W.a₁*x+W.a₃) = 1)
    (hs : s ∈ I) :
    ∃! r : A, r ∈ I ∧ W.Equation (x+(2*y+W.a₁*x+W.a₃)*s+a*r)
      (y+(-(W.a₁*y-(3*x^2+2*W.a₂*x+W.a₄)))*s+b*r) := by
  simp only [WeierstrassCurve.Affine.equation_iff'] at base ⊢
  refine trace_transport_plane_general I nil (traceTransportEq W)
    (fun u v => W.a₁*v-(3*u^2+2*W.a₂*u+W.a₄))
    (fun u v => 2*v+W.a₁*u+W.a₃) x y a b s base bez hs ?_ ?_
  · intro u v hu hv
    simp only [map_add,map_sub,map_mul,map_pow,hu,hv,and_self]
  · intro u v c d t
    exact ⟨_,trace_transport_taylor W u v c d t⟩

theorem trace_transport_plane_inf (nil : ∀ z ∈ I, IsNilpotent z)
    (W : WeierstrassCurve.Affine A) (x z a b s : A) (base : pdInfinityEq W x z = 0)
    (bez : a*pdInfinityFx W x z+b*pdInfinityFz W x z = 1) (hs : s ∈ I) :
    ∃! r : A, r ∈ I ∧ pdInfinityEq W (x+pdInfinityFz W x z*s+a*r)
      (z+(-pdInfinityFx W x z)*s+b*r) = 0 := by
  refine trace_transport_plane_general I nil (pdInfinityEq W) (pdInfinityFx W)
    (pdInfinityFz W) x z a b s base bez hs ?_ ?_
  · intro u v hu hv
    simp only [pdInfinityFx,pdInfinityFz,map_add,map_sub,map_mul,map_pow,hu,hv,and_self]
  · intro u v c d t
    exact ⟨_,trace_transport_taylor_inf W u v c d t⟩

end Q484.Crystal

