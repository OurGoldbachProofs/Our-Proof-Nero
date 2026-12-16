import Q484.Crystal.PDFreeSwitch
import Q484.Crystal.PDImplicit

namespace Q484.Crystal
variable {A S T : Type*} [CommRing A] [CommRing S] [CommRing T]
    [Algebra A S] [Algebra A T] {I : Ideal S} {J : Ideal T}
    {W : WeierstrassCurve.Affine A} {b c : A}

theorem pdPair_of_equation (nil : ∀ z ∈ I, IsNilpotent z)
    (hx : IsUnit (W.a₁*c - (3*b^2 + 2*W.a₂*b + W.a₄)))
    (hy : IsUnit (2*c + W.a₁*b + W.a₃))
    {x y : S} (mx : x ∈ I) (my : y ∈ I)
    (e : (W.map (algebraMap A S)).Equation (algebraMap A S b + x) (algebraMap A S c + y)) :
    PDPair W b c I x y := by
  refine ⟨mx,my,e,?_,?_⟩
  · have hn := nil _ (I.sub_mem (I.mul_mem_left (algebraMap A S W.a₁) my)
      (I.mul_mem_left (6*algebraMap A S b+3*x+2*algebraMap A S W.a₂) mx))
    have hu := hx.map (algebraMap A S)
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat] at hu
    convert hn.isUnit_add_left_of_commute hu (Commute.all _ _) using 1
    ring
  · have hn := nil _ (I.add_mem (I.mul_mem_left 2 my)
      (I.mul_mem_left (algebraMap A S W.a₁) mx))
    have hu := hy.map (algebraMap A S)
    simp only [map_add,map_mul,map_ofNat] at hu
    convert hn.isUnit_add_left_of_commute hu (Commute.all _ _) using 1
    ring

theorem pdImplicitSwitch (eq : W.Equation b c)
    (hx : IsUnit (W.a₁*c - (3*b^2 + 2*W.a₂*b + W.a₄)))
    (hy : IsUnit (2*c + W.a₁*b + W.a₃))
    (h : DividedPowers I) (k : DividedPowers J)
    {p a : ℕ} (hp : p.Prime) (ha : (p : A)^a = 0)
    {x : S} {v : T} (mx : x ∈ I) (mv : v ∈ J)
    (ss : pdFreeTo A h x h) (st : pdFreeTo A h x k)
    (tt : pdFreeTo A k v k) (ts : pdFreeTo A k v h) :
    ∃ (y : S) (u : T) (e : S ≃ₐ[A] T), PDPair W b c I x y ∧ PDPair W b c J u v ∧
      h.IsDPMorphism k e.toAlgHom.toRingHom ∧ k.IsDPMorphism h e.symm.toAlgHom.toRingHom ∧
      e x = u ∧ e y = v := by
  have ns := pdNilIdeal h hp (show (p : S)^a = 0 by simpa using congrArg (algebraMap A S) ha)
  have nt := pdNilIdeal k hp (show (p : T)^a = 0 by simpa using congrArg (algebraMap A T) ha)
  have hs := hy.map (algebraMap A S)
  have ht := hx.map (algebraMap A T)
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat] at hs ht
  obtain ⟨y,my,ey⟩ := pdImplicitY ns (W.map (algebraMap A S))
    (b := algebraMap A S b) (c := algebraMap A S c) (eq.map (algebraMap A S)) mx hs
  obtain ⟨u,mu,eu⟩ := pdImplicitX nt (W.map (algebraMap A T))
    (b := algebraMap A T b) (c := algebraMap A T c) (eq.map (algebraMap A T)) mv ht
  have s := pdPair_of_equation ns hx hy mx my ey
  have t := pdPair_of_equation nt hx hy mu mv eu
  obtain ⟨e,he⟩ := pdFreeSwitch s t h k hp ha ss st tt ts
  exact ⟨y,u,e,s,t,he⟩

end Q484.Crystal
