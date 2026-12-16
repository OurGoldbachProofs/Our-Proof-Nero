import Q484.Crystal.GraphRegular
import Q484.Crystal.GraphExtension

namespace Q484.Crystal
open MvPolynomial

variable {k S : Type*} [Field k] [CommRing S]

private theorem plane_eval_zero (W : WeierstrassCurve k)
    (x : W.toAffine.Point) (hx : x ∈ affineOpen W.toAffine) :
    eval (affineCoords W.toAffine x) (planeEquation W) = 0 := by
  have he : W.toAffine.Equation (affineCoords W.toAffine x false)
      (affineCoords W.toAffine x true) := by
    cases x with
    | zero => exact (hx rfl).elim
    | some a b h => exact h.1
  rw [WeierstrassCurve.Affine.equation_iff] at he
  simp only [planeEquation, planeCleared, map_sub, map_add, map_mul, map_pow,
    eval_C, eval_X, one_pow, mul_one]
  exact sub_eq_zero.mpr he

noncomputable def graph_point_eval (W : WeierstrassCurve k)
    (x : W.toAffine.Point) (hx : x ∈ affineOpen W.toAffine) :
    planeCoordinateRing W →+* k :=
  Ideal.Quotient.lift _ (eval (affineCoords W.toAffine x)) (by
    intro p hp
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp hp
    rw [hr, map_mul, plane_eval_zero W x hx, zero_mul])

theorem graph_evaluation (W : WeierstrassCurve k) (P Q : Bool → MvPolynomial Bool k)
    [Algebra (planeCoordinateRing W) S]
    [IsLocalization.Away (planeProjection W (Q false * Q true)) S]
    (g : planeCoordinateRing W →+* S)
    (hc : ∀ r : k, g (planeProjection W (C r)) =
      algebraMap (planeCoordinateRing W) S (planeProjection W (C r)))
    (hg : ∀ i, g (planeProjection W (X i)) *
      algebraMap (planeCoordinateRing W) S (planeProjection W (Q i)) =
      algebraMap (planeCoordinateRing W) S (planeProjection W (P i)))
    (x y : W.toAffine.Point) (h : onGraph W.toAffine P Q x y) :
    ∃ v : S →+* k, v.comp (algebraMap (planeCoordinateRing W) S) =
        graph_point_eval W x h.1 ∧
      v.comp g = graph_point_eval W y h.2.2.1 := by
  let d := planeProjection W (Q false * Q true)
  have hu : IsUnit (graph_point_eval W x h.1 d) := by
    change IsUnit (eval (affineCoords W.toAffine x) (Q false * Q true))
    rw [map_mul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (h.2.1 false) (h.2.1 true))
  let v : S →+* k := IsLocalization.Away.lift d hu
  have hv (a : planeCoordinateRing W) :
      v (algebraMap (planeCoordinateRing W) S a) = graph_point_eval W x h.1 a :=
    IsLocalization.Away.lift_eq d hu a
  have hp (p : MvPolynomial Bool k) :
      v (algebraMap (planeCoordinateRing W) S (planeProjection W p)) =
        eval (affineCoords W.toAffine x) p := hv _
  refine ⟨v,RingHom.ext hv,?_⟩
  apply RingHom.ext
  intro a
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  change v (g (planeProjection W p)) = eval (affineCoords W.toAffine y) p
  induction p using MvPolynomial.induction_on with
  | C r => rw [hc, hp, eval_C, eval_C]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul_X a i ha =>
    have hi := congrArg v (hg i)
    rw [map_mul, hp, hp] at hi
    rw [map_mul, map_mul, map_mul, map_mul, ha, eval_X, h.2.2.2 i,
      (eq_div_iff (h.2.1 i)).mpr hi]

end Q484.Crystal
