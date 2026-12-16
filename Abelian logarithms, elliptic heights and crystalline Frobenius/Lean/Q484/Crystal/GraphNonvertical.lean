import Q484.Crystal.GraphLaw
import Q484.Crystal.AvoidVertical
import Q484.Crystal.GraphExtension

namespace Q484.Crystal
open Filter MvPolynomial

variable {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k]

theorem graph_law_cofinite (E : WeierstrassCurve.Affine k) [E.IsElliptic]
    (P Q : Bool → MvPolynomial Bool k) (law : graphLaw E P Q)
    {a b c d : E.Point} (ha : onGraph E P Q a b) (hc : onGraph E P Q c d)
    (hne : affineCoords E b false ≠ affineCoords E d false) :
    ∀ x u, onGraph E P Q x u → ∀ᶠ y in cofinite, ∀ v w,
      onGraph E P Q y v → onGraph E P Q (x+y) w → w = u + v := by
  rw [ha.2.2.2 false, hc.2.2.2 false] at hne
  intro x u hx
  filter_upwards [avoid_vertical_abscissa E (affineCoords E x false),
    avoid_vertical E (P false) (Q false) a c ha.1 hc.1 (ha.2.1 false)
      (hc.2.1 false) hne (affineCoords E u false)] with y hy hz
  intro v w hv hw
  have huv : affineCoords E u false ≠ affineCoords E v false := by
    intro he
    apply hz.2
    exact (div_eq_iff (hv.2.1 false)).mp ((hv.2.2.2 false).symm.trans he.symm)
  symm
  exact law ![x,y,x+y] ![u,v,w] (by
    intro j
    fin_cases j
    · exact hx
    · exact hv
    · exact hw) hy.2.symm huv rfl

theorem extend_nonvertical_graph {B : Type*} [CommRing B] [Infinite k]
    (s : B →+* k) (W : WeierstrassCurve B) [(W.map s).toAffine.IsElliptic]
    (P Q : Bool → MvPolynomial Bool B)
    (eq : planeEquation W ∣ planeCleared W (P false) (Q false) (P true) (Q true))
    (law : graphLaw (W.map s).toAffine (MvPolynomial.map s ∘ P) (MvPolynomial.map s ∘ Q))
    {a b c d : (W.map s).toAffine.Point}
    (ha : onGraph (W.map s).toAffine (MvPolynomial.map s ∘ P) (MvPolynomial.map s ∘ Q) a b)
    (hc : onGraph (W.map s).toAffine (MvPolynomial.map s ∘ P) (MvPolynomial.map s ∘ Q) c d)
    (hne : affineCoords (W.map s).toAffine b false ≠ affineCoords (W.map s).toAffine d false) :
    ∃! F : AddMonoid.End (W.map s).toAffine.Point, ∀ x y,
      onGraph (W.map s).toAffine (MvPolynomial.map s ∘ P) (MvPolynomial.map s ∘ Q) x y → F x = y :=
  extend_specialized_graph s W P Q eq (fun i => ⟨a,ha.1,ha.2.1 i⟩)
    (graph_law_cofinite _ _ _ law ha hc hne)

end Q484.Crystal
