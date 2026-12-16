import Q484.Crystal.GraphLaw
import Q484.Crystal.UniversalSpread

namespace Q484.Crystal
open Polynomial

theorem generic_graph_law {k : Type*} [Field k] [DecidableEq k]
    (E : WeierstrassCurve.Affine k) (P Q : Bool → MvPolynomial Bool k)
    (F : AddMonoid.End E.Point) (acts : ∀ x y, onGraph E P Q x y → F x = y) :
    graphLaw E P Q := by
  intro x y graph _ _ hx
  have h := congrArg (fun z => F z) hx
  change F (x 0 + x 1) = F (x 2) at h
  rw [map_add,acts _ _ (graph 0),acts _ _ (graph 1),acts _ _ (graph 2)] at h
  exact h

/-- The model is finite type over the parameter line. No extension of the
generic endomorphism over that line is assumed. -/
theorem spread_graph_law (k : Type*) [Field k] [IsAlgClosed k] [DecidableEq k]
    {B L : Type*} [CommRing B] [Algebra k[X] B] [Algebra.FiniteType k[X] B]
    [Field L] [DecidableEq L] [IsAlgClosed L] [Algebra k[X] L] [Algebra (RatFunc k) L]
    [IsScalarTower k[X] (RatFunc k) L] [Algebra.IsAlgebraic (RatFunc k) L]
    (g : B →ₐ[k[X]] L) (W : WeierstrassCurve B) [W.IsElliptic]
    (P Q : Bool → MvPolynomial Bool B)
    (F : AddMonoid.End (W.map g.toRingHom).toAffine.Point)
    (acts : ∀ x y, onGraph (W.map g.toRingHom).toAffine
      (MvPolynomial.map g.toRingHom ∘ P) (MvPolynomial.map g.toRingHom ∘ Q) x y → F x = y) :
    ∃ f : k[X], f ≠ 0 ∧ ∀ j : k, f.eval j ≠ 0 →
      ∃ s : B →+* k, (∀ p : k[X], s (algebraMap k[X] B p) = p.eval j) ∧
        graphLaw (W.map s).toAffine (MvPolynomial.map s ∘ P) (MvPolynomial.map s ∘ Q) := by
  have h := (valid_chord_iff g.toRingHom W P Q).mpr (generic_graph_law _ _ _ F acts)
  obtain ⟨f,hf,hs⟩ := spread_universal_law k g _ _ _ h
  refine ⟨f,hf,fun j hj => ?_⟩
  obtain ⟨s,hs,law⟩ := hs j hj
  exact ⟨s,hs,(valid_chord_iff s W P Q).mp law⟩

end Q484.Crystal
