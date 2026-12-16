import Q484.Crystal.PDAffineSwitch
import Q484.Crystal.PDChange

namespace Q484.Crystal
variable {A S T : Type*} [CommRing A] [CommRing S] [CommRing T]
    {I : Ideal S} {J : Ideal T}

theorem pdEndpoint_unique (W : WeierstrassCurve.Affine T) (k : DividedPowers J)
    {p a : ℕ} (hp : p.Prime) (ha : (p : T)^a = 0)
    {x y u v : T} (h : W.Equation x y) (h' : W.Equation u v)
    (mx : u - x ∈ J) (my : v - y ∈ J)
    (hx : IsUnit (W.a₁*y - (3*x^2 + 2*W.a₂*x + W.a₄)))
    (hy : IsUnit (2*y + W.a₁*x + W.a₃)) :
    u = x ↔ v = y := by
  have nil (t : T) (ht : t ∈ J) : IsNilpotent t :=
    ⟨p^a,pd_nilpotent k ht ha (Nat.dvd_factorial (pow_pos hp.pos a) le_rfl)⟩
  rw [W.equation_iff'] at h h'
  constructor
  · rintro rfl
    have unit := (nil _ my).isUnit_add_left_of_commute hy (Commute.all _ _)
    apply sub_eq_zero.mp
    apply unit.mul_left_cancel
    linear_combination h' - h
  · rintro rfl
    have mem := J.mul_mem_left (-(u + 2*x + W.a₂)) mx
    have unit := (nil _ mem).isUnit_add_left_of_commute hx (Commute.all _ _)
    apply sub_eq_zero.mp
    apply unit.mul_left_cancel
    linear_combination h' - h

variable [Algebra A S] [Algebra A T]

theorem pdGenerated_ext (h : DividedPowers I) (k : DividedPowers J)
    (f g : S →ₐ[A] T) (hf : h.IsDPMorphism k f.toRingHom)
    (hg : h.IsDPMorphism k g.toRingHom) {x y : S} (mx : x ∈ I) (my : y ∈ I)
    (ex : f x = g x) (ey : f y = g y) (z : S)
    (hz : z ∈ Algebra.adjoin A (Set.range (fun n => h.dpow n x) ∪
      Set.range (fun n => h.dpow n y))) : f z = g z := by
  have eq (t : S) (ht : t ∈ I) (et : f t = g t) (n : ℕ) :
      f (h.dpow n t) = g (h.dpow n t) := by
    change f.toRingHom (h.dpow n t) = g.toRingHom (h.dpow n t)
    rw [hf.map_dpow ht,hg.map_dpow ht]
    exact congrArg (k.dpow n) et
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
  · rintro _ (⟨n,rfl⟩ | ⟨n,rfl⟩)
    · exact eq x mx ex n
    · exact eq y my ey n
  · intro r
    rw [f.commutes,g.commutes]
  · intro i j _ _ hi hj
    rw [map_add,map_add,hi,hj]
  · intro i j _ _ hi hj
    rw [map_mul,map_mul,hi,hj]

theorem pdEnvelopeSwitch_unique (W : WeierstrassCurve.Affine T)
    (h : DividedPowers I) (k : DividedPowers J)
    {p a : ℕ} (hp : p.Prime) (ha : (p : T)^a = 0)
    (f g : S →ₐ[A] T) (hf : h.IsDPMorphism k f.toRingHom)
    (hg : h.IsDPMorphism k g.toRingHom) {x y : S} (mx : x ∈ I) (my : y ∈ I)
    (b c : T) (ef : W.Equation (b + f x) (c + f y)) (eg : W.Equation (b + g x) (c + g y))
    (hx : IsUnit (W.a₁*(c + g y) -
      (3*(b + g x)^2 + 2*W.a₂*(b + g x) + W.a₄)))
    (hy : IsUnit (2*(c + g y) + W.a₁*(b + g x) + W.a₃))
    (e : f x = g x ∨ f y = g y)
    (gen : Algebra.adjoin A (Set.range (fun n => h.dpow n x) ∪
      Set.range (fun n => h.dpow n y)) = ⊤) : f = g := by
  have mem (t : S) (ht : t ∈ I) (d : T) : d + f t - (d + g t) ∈ J := by
    rw [add_sub_add_left_eq_sub]
    exact J.sub_mem (hf.1 (Ideal.mem_map_of_mem f.toRingHom ht))
      (hg.1 (Ideal.mem_map_of_mem g.toRingHom ht))
  have he := pdEndpoint_unique W k hp ha eg ef (mem x mx b) (mem y my c) hx hy
  simp only [add_right_inj] at he
  have ex : f x = g x := e.elim id he.mpr
  apply DFunLike.ext
  intro z
  exact pdGenerated_ext h k f g hf hg mx my ex (he.mp ex) z (by rw [gen]; trivial)

theorem pdSwitch_evaluate {R : Type*} [CommRing R] [Algebra R A]
    (P Q : PDCoordinate R A) (h : DividedPowers I) (k : DividedPowers J)
    (f : S →ₐ[A] T) (hf : h.IsDPMorphism k f.toRingHom)
    {y : S} (my : y ∈ I) (t : pdNormalized P.deriv) :
    f (pdEvaluate h y (Finsupp.mapRange (algebraMap A S) (map_zero _) (P.switch Q t).val)) =
    pdEvaluate k (f y) (Finsupp.mapRange (algebraMap A T) (map_zero _) (P.switch Q t).val) := by
  apply pdEvaluate_change h k f.toRingHom hf my 1 (f y) (one_mul _).symm
    (hf.1 (Ideal.mem_map_of_mem f.toRingHom my))
  intro n
  rw [Finsupp.mapRange_apply,Finsupp.mapRange_apply,one_pow,mul_one]
  exact (f.commutes _).symm

end Q484.Crystal
