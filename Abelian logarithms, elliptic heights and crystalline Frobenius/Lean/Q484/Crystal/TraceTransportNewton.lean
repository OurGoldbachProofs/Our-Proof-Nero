import Q484.Crystal.PDImplicit
import Q484.Crystal.PDInfinity
import Q484.Crystal.KahlerSmooth

namespace Q484.Crystal

variable {A : Type*} [CommRing A] (I : Ideal A)

private theorem trace_newton_direction (nil : ∀ z ∈ I, IsNilpotent z)
    (F D E : A → A → A) (a b : A)
    (base : F a b ∈ I)
    (smooth : IsCoprime (Ideal.Quotient.mk I (D a b)) (Ideal.Quotient.mk I (E a b)))
    (congr : ∀ x y, Ideal.Quotient.mk I x = Ideal.Quotient.mk I a →
      Ideal.Quotient.mk I y = Ideal.Quotient.mk I b →
      Ideal.Quotient.mk I (D x y) = Ideal.Quotient.mk I (D a b) ∧
      Ideal.Quotient.mk I (E x y) = Ideal.Quotient.mk I (E a b))
    (taylor : ∀ x y u v s : A, ∃ w : A,
      F (x+u*s) (y+v*s) = F x y + (u*D x y+v*E x y)*s + s^2*w) :
    ∃ x y : A, Ideal.Quotient.mk I x = Ideal.Quotient.mk I a ∧
      Ideal.Quotient.mk I y = Ideal.Quotient.mk I b ∧ F x y = 0 := by
  obtain ⟨p,q,h⟩ := smooth
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective p
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective q
  have red (x w t : A) (ht : t ∈ I) : Ideal.Quotient.mk I (x+w*t) = Ideal.Quotient.mk I x := by
    rw [map_add,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr ht,mul_zero,add_zero]
  let G := fun t => F (a+u*t) (b+v*t)
  let H := fun t => u*D (a+u*t) (b+v*t) + v*E (a+u*t) (b+v*t)
  have unit (t : A) (ht : t ∈ I) : IsUnit (H t) := by
    obtain ⟨hd,he⟩ := congr _ _ (red a u t ht) (red b v t ht)
    have hm : H t - 1 ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      unfold H
      rw [map_sub,map_one,map_add,map_mul,map_mul,hd,he,h,sub_self]
    convert (nil _ hm).isUnit_add_left_of_commute isUnit_one (Commute.all _ _) using 1
    ring
  have exp (t s : A) : ∃ w : A, G (t+s) = G t + H t*s + s^2*w := by
    unfold G H
    rw [mul_add u,mul_add v,← add_assoc a,← add_assoc b]
    exact taylor _ _ _ _ _
  obtain ⟨t,ht,eq⟩ := pdImplicit nil G H (by simpa [G] using base) unit exp
  exact ⟨_,_,red a u t ht,red b v t ht,eq⟩

def traceTransportEq (W : WeierstrassCurve.Affine A) (x y : A) : A :=
  y^2 + W.a₁*x*y + W.a₃*y - (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆)

theorem trace_transport_taylor (W : WeierstrassCurve.Affine A) (x y u v s : A) :
    traceTransportEq W (x+u*s) (y+v*s) = traceTransportEq W x y +
      (u*(W.a₁*y - (3*x^2+2*W.a₂*x+W.a₄))+v*(2*y+W.a₁*x+W.a₃))*s +
      s^2*(v^2 + W.a₁*u*v - (3*x*u^2 + u^3*s + W.a₂*u^2)) := by
  unfold traceTransportEq
  ring

set_option maxHeartbeats 900000 in
theorem trace_transport_taylor_inf (W : WeierstrassCurve.Affine A) (x z u v s : A) :
    pdInfinityEq W (x+u*s) (z+v*s) = pdInfinityEq W x z +
      (u*pdInfinityFx W x z + v*pdInfinityFz W x z)*s +
      s^2*(W.a₁*u*v + W.a₃*v^2 - (3*x*u^2 + u^3*s) -
      W.a₂*(u^2*z+2*x*u*v+u^2*v*s) - W.a₄*(x*v^2+2*u*z*v+u*v^2*s) -
      W.a₆*(3*z*v^2+v^3*s)) := by
  simp only [pdInfinityEq,pdInfinityFx,pdInfinityFz,Algebra.algebraMap_self_apply]
  ring

theorem trace_transport_newton (nil : ∀ z ∈ I, IsNilpotent z)
    (W : WeierstrassCurve.Affine A) (a b : A)
    (base : b^2 + W.a₁*a*b + W.a₃*b - (a^3 + W.a₂*a^2 + W.a₄*a + W.a₆) ∈ I)
    (smooth : IsCoprime (Ideal.Quotient.mk I (W.a₁*b - (3*a^2+2*W.a₂*a+W.a₄)))
      (Ideal.Quotient.mk I (2*b+W.a₁*a+W.a₃))) :
    ∃ x y : A, Ideal.Quotient.mk I x = Ideal.Quotient.mk I a ∧
      Ideal.Quotient.mk I y = Ideal.Quotient.mk I b ∧ W.Equation x y := by
  simp only [WeierstrassCurve.Affine.equation_iff']
  refine trace_newton_direction I nil
    (fun x y => y^2 + W.a₁*x*y + W.a₃*y - (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆))
    (fun x y => W.a₁*y - (3*x^2+2*W.a₂*x+W.a₄))
    (fun x y => 2*y+W.a₁*x+W.a₃) a b base smooth ?_ ?_
  · intro x y hx hy
    simp only [map_add,map_sub,map_mul,map_pow,hx,hy,and_self]
  · intro x y u v s
    exact ⟨_,trace_transport_taylor W x y u v s⟩

set_option maxHeartbeats 900000 in
theorem trace_transport_newton_inf (nil : ∀ z ∈ I, IsNilpotent z)
    (W : WeierstrassCurve.Affine A) (a b : A)
    (base : pdInfinityEq W a b ∈ I)
    (smooth : IsCoprime (Ideal.Quotient.mk I (pdInfinityFx W a b))
      (Ideal.Quotient.mk I (pdInfinityFz W a b))) :
    ∃ x z : A, Ideal.Quotient.mk I x = Ideal.Quotient.mk I a ∧
      Ideal.Quotient.mk I z = Ideal.Quotient.mk I b ∧ pdInfinityEq W x z = 0 := by
  refine trace_newton_direction I nil (pdInfinityEq W) (pdInfinityFx W) (pdInfinityFz W)
    a b base smooth ?_ ?_
  · intro x z hx hz
    simp only [pdInfinityFx,pdInfinityFz,map_add,map_sub,map_mul,map_pow,hx,hz,and_self]
  · intro x z u v s
    exact ⟨_,trace_transport_taylor_inf W x z u v s⟩

open WeierstrassCurve in
theorem trace_transport_newton_pow (nil : ∀ z ∈ I, IsNilpotent z)
    (W W' : WeierstrassCurve.Affine A) [W.IsElliptic]
    (q : ℕ) (g : A →+* A ⧸ I) (hg : ∀ a, g a = Ideal.Quotient.mk I (a^q))
    (hw : W'.map (Ideal.Quotient.mk I) = W.map g)
    (a b : A) (eq : W.Equation a b) :
    ∃ x y : A, Ideal.Quotient.mk I x = Ideal.Quotient.mk I (a^q) ∧
      Ideal.Quotient.mk I y = Ideal.Quotient.mk I (b^q) ∧ W'.Equation x y := by
  have h : (W'.map (Ideal.Quotient.mk I)).Equation
      (Ideal.Quotient.mk I (a^q)) (Ideal.Quotient.mk I (b^q)) := by
    rw [hw,← hg,← hg]
    exact eq.map g
  have hs := smooth_partials_coprime (W.map g) (eq.map g)
  rw [← hw,hg a,hg b] at hs
  apply trace_transport_newton I nil
  · apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [Affine.equation_iff'] at h
    simpa only [map_add,map_mul,map_sub,map_pow,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆] using h
  · simpa only [map_add,map_mul,map_sub,map_pow,map_ofNat,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄]
      using hs

open WeierstrassCurve in
theorem trace_transport_newton_inf_pow (nil : ∀ z ∈ I, IsNilpotent z)
    (W W' : WeierstrassCurve.Affine A)
    (q : ℕ) (g : A →+* A ⧸ I) (hg : ∀ a, g a = Ideal.Quotient.mk I (a^q))
    (hw : W'.map (Ideal.Quotient.mk I) = W.map g)
    (a b : A) (eq : pdInfinityEq W a b = 0) (unit : IsUnit (pdInfinityFz W a b)) :
    ∃ x z : A, Ideal.Quotient.mk I x = Ideal.Quotient.mk I (a^q) ∧
      Ideal.Quotient.mk I z = Ideal.Quotient.mk I (b^q) ∧ pdInfinityEq W' x z = 0 := by
  have h : pdInfinityEq (W.map g) (g a) (g b) = 0 := by
    simpa only [pdInfinityEq,Algebra.algebraMap_self_apply,map_add,map_mul,map_sub,map_pow,
      map_zero,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆] using congrArg g eq
  have hu : IsUnit (pdInfinityFz (W.map g) (g a) (g b)) := by
    simpa only [pdInfinityFz,Algebra.algebraMap_self_apply,map_add,map_mul,map_sub,map_pow,
      map_one,map_ofNat,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆] using unit.map g
  rw [← hw,hg a,hg b] at h hu
  apply trace_transport_newton_inf I nil
  · apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [pdInfinityEq,Algebra.algebraMap_self_apply,map_add,map_mul,map_sub,map_pow,
      Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆] using h
  · have hz : IsUnit (Ideal.Quotient.mk I (pdInfinityFz W' (a^q) (b^q))) := by
      simpa only [pdInfinityFz,Algebra.algebraMap_self_apply,map_add,map_mul,map_sub,map_pow,
        map_one,map_ofNat,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆] using hu
    exact ⟨0,↑hz.unit⁻¹,by rw [zero_mul,zero_add]; exact hz.unit.inv_val⟩

end Q484.Crystal
