import Q484.Crystal.KahlerWedge

namespace Q484.Crystal
open KaehlerDifferential WeierstrassCurve

variable {A R : Type*} [CommRing A] [CommRing R]

theorem smooth_partials_coprime (W : WeierstrassCurve.Affine A) [W.IsElliptic]
    {x y : A} (h : W.Equation x y) :
    IsCoprime (W.a₁*y - (3*x^2 + 2*W.a₂*x + W.a₄)) (2*y + W.a₁*x + W.a₃) := by
  let a := W.a₁*y - (3*x^2 + 2*W.a₂*x + W.a₄)
  let b := 2*y + W.a₁*x + W.a₃
  change IsCoprime a b
  suffices (1 : A) ∈ Ideal.span ({a,b} : Set A) from Ideal.mem_span_pair.mp this
  by_contra hn
  obtain ⟨I,hI,hle⟩ := Ideal.exists_le_maximal (Ideal.span ({a,b} : Set A))
    (fun ht => hn (by rw [ht]; trivial))
  let _ := Ideal.Quotient.field I
  let f := Ideal.Quotient.mk I
  have ha : f a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (hle (Ideal.subset_span (by simp)))
  have hb : f b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (hle (Ideal.subset_span (by simp)))
  have hh := ((W.map f).nonsingular_iff' _ _).mp
    ((W.map f).equation_iff_nonsingular.mp (h.map f))
  simp only [a,b,map_sub,map_add,map_mul,map_pow,map_ofNat] at ha hb
  exact hh.2.elim (fun h' => h' ha) (fun h' => h' hb)

variable [Algebra R A]

theorem weierstrass_differential (W : WeierstrassCurve.Affine R) {x y : A}
    (h : (W.map (algebraMap R A)).Equation x y) :
    (algebraMap R A W.a₁*y - (3*x^2 + 2*algebraMap R A W.a₂*x + algebraMap R A W.a₄)) •
      D R A x + (2*y + algebraMap R A W.a₁*x + algebraMap R A W.a₃) • D R A y = 0 := by
  have he := congrArg (D R A) (((W.map (algebraMap R A)).equation_iff' x y).mp h)
  simp only [Affine.map, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_sub, map_add,
    Derivation.leibniz, Derivation.map_algebraMap, map_zero, pow_two, pow_succ x 2] at he
  convert he using 1
  module

theorem weierstrass_wedge_zero (W : WeierstrassCurve.Affine R) [W.IsElliptic] {x y : A}
    (h : (W.map (algebraMap R A)).Equation x y)
    (gen : ∀ z : A, ∃ t ∈ Algebra.adjoin R ({x,y} : Set A),
      IsUnit t ∧ z*t ∈ Algebra.adjoin R ({x,y} : Set A)) :
    Subsingleton (⋀[A]^2 (KaehlerDifferential R A)) := by
  obtain ⟨w,hw⟩ := kahler_cyclic_of_pair R x y gen
    (smooth_partials_coprime _ h) (weierstrass_differential W h)
  exact cyclic_wedge_zero w hw

end Q484.Crystal
