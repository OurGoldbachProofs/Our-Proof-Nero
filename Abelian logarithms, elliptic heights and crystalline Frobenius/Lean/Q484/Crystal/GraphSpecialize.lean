import Q484.Crystal.GraphSpread
import Q484.Crystal.GraphNonvertical
import Q484.Crystal.PointWitness
import Q484.Crystal.JSpread

namespace Q484.Crystal
open Polynomial

theorem specialize_graph (k : Type*) [Field k] [IsAlgClosed k] [Infinite k] [DecidableEq k]
    {B L : Type*} [CommRing B] [Algebra k[X] B] [Algebra.FiniteType k[X] B]
    [Field L] [DecidableEq L] [IsAlgClosed L] [Algebra k[X] L] [Algebra (RatFunc k) L]
    [IsScalarTower k[X] (RatFunc k) L] [Algebra.IsAlgebraic (RatFunc k) L]
    (g : B →ₐ[k[X]] L) (W : WeierstrassCurve B) [W.IsElliptic]
    (P Q : Bool → MvPolynomial Bool B)
    (F : AddMonoid.End (W.map g.toRingHom).toAffine.Point)
    (acts : ∀ x y, onGraph (W.map g.toRingHom).toAffine
      (MvPolynomial.map g.toRingHom ∘ P) (MvPolynomial.map g.toRingHom ∘ Q) x y → F x = y)
    (hg : Function.Injective g) (hj : (W.map g.toRingHom).j = algebraMap k[X] L X)
    (eq : planeEquation W ∣ planeCleared W (P false) (Q false) (P true) (Q true))
    (p q : Bool → B)
    (hp : W.toAffine.Equation (p false) (p true))
    (hq : W.toAffine.Equation (q false) (q true))
    (dp : ∀ i, IsUnit (MvPolynomial.eval p (Q i)))
    (dq : ∀ i, IsUnit (MvPolynomial.eval q (Q i)))
    (d : IsUnit (MvPolynomial.eval p (P false) * MvPolynomial.eval q (Q false) -
      MvPolynomial.eval q (P false) * MvPolynomial.eval p (Q false))) :
    ∃ f : k[X], f ≠ 0 ∧ ∀ j : k, f.eval j ≠ 0 →
      ∃ s : B →+* k, (∀ r : k[X], s (algebraMap k[X] B r) = r.eval j) ∧
        (W.map s).j = j ∧ ∃! F : AddMonoid.End (W.map s).toAffine.Point, ∀ x y,
          onGraph (W.map s).toAffine (MvPolynomial.map s ∘ P) (MvPolynomial.map s ∘ Q) x y →
            F x = y := by
  obtain ⟨f,hf,h⟩ := spread_graph_law k g W P Q F acts
  refine ⟨f,hf,fun j hj' => ?_⟩
  obtain ⟨s,hs,law⟩ := h j hj'
  refine ⟨s,hs,j_spread g hg W hj s j hs,?_⟩
  obtain ⟨nz,a,ha,c,hc,hda,hdc,hne⟩ := point_witness s W P Q p q hp hq dp dq d
  obtain ⟨U,_,u,hu⟩ := specialized_partial_map s W P Q eq nz
  have ga : onGraph (W.map s).toAffine (MvPolynomial.map s ∘ P)
      (MvPolynomial.map s ∘ Q) a (u a) := ⟨ha,hda,(hu a).2 ((hu a).1.mpr ⟨ha,hda⟩)⟩
  have gc : onGraph (W.map s).toAffine (MvPolynomial.map s ∘ P)
      (MvPolynomial.map s ∘ Q) c (u c) := ⟨hc,hdc,(hu c).2 ((hu c).1.mpr ⟨hc,hdc⟩)⟩
  apply extend_nonvertical_graph s W P Q eq law ga gc
  rw [ga.2.2.2 false,gc.2.2.2 false]
  exact hne

end Q484.Crystal
