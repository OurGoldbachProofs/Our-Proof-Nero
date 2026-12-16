import Q484.Crystal.GraphSpecialize
import Q484.Crystal.GraphModel
import Q484.Crystal.GraphWitnessExist
import Q484.Crystal.PlaneVanish
import Q484.Crystal.ClearedVanish

namespace Q484.Crystal
open Polynomial

/-- Specialization on a principal open, preserving the rational formula
and the point-group law. The coefficient algebra is constructed here. -/
theorem geometric_graph (k : Type*) [Field k] [IsAlgClosed k] [Infinite k] [DecidableEq k]
    {L : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    [Algebra k[X] L] [Algebra (RatFunc k) L]
    [IsScalarTower k[X] (RatFunc k) L] [Algebra.IsAlgebraic (RatFunc k) L]
    (W : WeierstrassCurve L) [W.IsElliptic] (hj : W.j = algebraMap k[X] L X)
    (P Q : Bool → MvPolynomial Bool L) (F : AddMonoid.End W.toAffine.Point)
    (inf : Set.Infinite (Set.range F))
    (nz : ∀ i, ∃ z ∈ affineOpen W.toAffine,
      MvPolynomial.eval (affineCoords W.toAffine z) (Q i) ≠ 0)
    (formula : ∀ z ∈ affineOpen W.toAffine, (∀ i,
      MvPolynomial.eval (affineCoords W.toAffine z) (Q i) ≠ 0) →
      onGraph W.toAffine P Q z (F z)) :
    ∃ B : Subalgebra k[X] L, Algebra.FiniteType k[X] B ∧
      ∃ (W' : WeierstrassCurve B) (P' Q' : Bool → MvPolynomial Bool B)
        (_ : W'.IsElliptic), W'.map B.val.toRingHom = W ∧
        MvPolynomial.map B.val.toRingHom ∘ P' = P ∧
        MvPolynomial.map B.val.toRingHom ∘ Q' = Q ∧
        planeEquation W' ∣ planeCleared W' (P' false) (Q' false) (P' true) (Q' true) ∧
        ∃ f : k[X], f ≠ 0 ∧ ∀ j : k, f.eval j ≠ 0 →
          ∃ s : B →+* k, (∀ r : k[X], s (algebraMap k[X] B r) = r.eval j) ∧
            (W'.map s).j = j ∧ ∃! G : AddMonoid.End (W'.map s).toAffine.Point, ∀ x y,
              onGraph (W'.map s).toAffine (MvPolynomial.map s ∘ P')
                (MvPolynomial.map s ∘ Q') x y → G x = y := by
  obtain ⟨p,q,hp,hq,dp,dq,d⟩ := graph_witness_exist W P Q F inf nz formula
  have eq := plane_dvd_cofinite W _ (planeCleared_cofinite W P Q nz
    (Filter.Eventually.of_forall fun z hz hn => ⟨F z,formula z hz hn⟩))
  obtain ⟨B,hB,W',P',Q',hw,hW,hP,hQ,eq',p',q',hp',hq',dp',dq',d'⟩ :=
    graph_model k W P Q p q hp hq dp dq d eq
  have eP : MvPolynomial.map B.val.toRingHom ∘ P' = P := funext hP
  have eQ : MvPolynomial.map B.val.toRingHom ∘ Q' = Q := funext hQ
  refine ⟨B,hB,W',P',Q',hw,hW,eP,eQ,eq',?_⟩
  subst W
  refine specialize_graph k B.val W' P' Q' F ?_ (fun _ _ he => Subtype.ext he)
    hj eq' p' q' hp' hq' dp' dq' d'
  rw [eP,eQ]
  intro x y h
  have hx := formula x h.1 h.2.1
  exact affineCoords_inj _ hx.2.2.1 h.2.2.1
    (funext fun i => (hx.2.2.2 i).trans (h.2.2.2 i).symm)

end Q484.Crystal
