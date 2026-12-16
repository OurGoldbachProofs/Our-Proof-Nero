import Q484.Crystal.GraphCharts
import Q484.Crystal.GraphEvaluation

namespace Q484.Crystal
open MvPolynomial

/-- The principal open and a translate cover the point group. On the
principal open the endomorphism agrees pointwise with a single ring
map into the localization. On the translate subtract the value at t. -/
theorem graph_regular_charts {k B : Type*} [Field k] [DecidableEq k] [Infinite k]
    [IsAlgClosed k] [CommRing B] (s : B →+* k) (W : WeierstrassCurve B) [W.IsElliptic]
    (P Q : Bool → MvPolynomial Bool B)
    (eq : planeEquation W ∣ planeCleared W (P false) (Q false) (P true) (Q true))
    (unique : ∃! F : AddMonoid.End (W.map s).toAffine.Point, ∀ x y,
      onGraph (W.map s).toAffine (MvPolynomial.map s ∘ P) (MvPolynomial.map s ∘ Q) x y →
        F x = y) :
    let T := W.map s
    let E := T.toAffine
    let p := MvPolynomial.map s ∘ P
    let q := MvPolynomial.map s ∘ Q
    let D := {x | x ∈ affineOpen E ∧ ∀ i, eval (affineCoords E x) (q i) ≠ 0}
    let S := Localization.Away (planeProjection T (q false * q true))
    let f := (algebraMap (planeCoordinateRing T) S).comp (planeProjection T)
    Dᶜ.Finite ∧ ∃ (F : AddMonoid.End E.Point) (g : planeCoordinateRing T →+* S),
      (∀ r : k, g (planeProjection T (C r)) = f (C r)) ∧
      (∀ i, g (planeProjection T (X i)) * f (q i) = f (p i)) ∧
      (∀ x, x ∈ D → ∃ h : onGraph E p q x (F x), ∃ v : S →+* k,
        v.comp (algebraMap (planeCoordinateRing T) S) = graph_point_eval T x h.1 ∧
        v.comp g = graph_point_eval T (F x) h.2.2.1) ∧
      ∃ t ∈ D, ∀ x, (x ∈ D ∨ x+t ∈ D) ∧ F x = F (x+t) - F t := by
  intro T E p q D S f
  obtain ⟨hD,F,hF,t,ht,hc⟩ := graph_charts s W P Q eq unique
  have he : planeEquation T ∣ planeCleared T (p false) (q false) (p true) (q true) :=
    plane_specialize s W W _ _ _ _ eq
  obtain ⟨g,hg,hxy⟩ := graphRegularAway (S := S) T T p q he
  refine ⟨hD,F,g,hg,hxy,?_,t,ht,fun x => ⟨hc x,?_⟩⟩
  · intro x hx
    exact ⟨hF x hx,graph_evaluation T p q g hg hxy x (F x) (hF x hx)⟩
  · rw [map_add,add_sub_cancel_right]

end Q484.Crystal
