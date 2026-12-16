import Q484.Crystal.GraphPoint
import Q484.Crystal.PartialHom

namespace Q484.Crystal
open MvPolynomial Filter

variable {k : Type*} [Field k]

def onGraph (E : WeierstrassCurve.Affine k) (P Q : Bool → MvPolynomial Bool k)
    (x y : E.Point) : Prop :=
  x ∈ affineOpen E ∧ (∀ i, eval (affineCoords E x) (Q i) ≠ 0) ∧
  y ∈ affineOpen E ∧ ∀ i, affineCoords E y i =
    eval (affineCoords E x) (P i) / eval (affineCoords E x) (Q i)

/-- Closure under the chord law is tested only on triples in the affine
domain. The output is a total endomorphism of the geometric point group. -/
theorem extend_specialized_graph {B : Type*} [CommRing B] [DecidableEq k]
    [IsAlgClosed k] [Infinite k] (s : B →+* k) (W : WeierstrassCurve B)
    [(W.map s).toAffine.IsElliptic] (P Q : Bool → MvPolynomial Bool B)
    (eq : planeEquation W ∣ planeCleared W (P false) (Q false) (P true) (Q true))
    (nz : ∀ i, ∃ z ∈ affineOpen (W.map s).toAffine,
      eval (affineCoords (W.map s).toAffine z) (MvPolynomial.map s (Q i)) ≠ 0)
    (law : ∀ x u, onGraph (W.map s).toAffine (MvPolynomial.map s ∘ P) (MvPolynomial.map s ∘ Q) x u → ∀ᶠ y in cofinite, ∀ v w,
      onGraph (W.map s).toAffine (MvPolynomial.map s ∘ P) (MvPolynomial.map s ∘ Q) y v →
      onGraph (W.map s).toAffine (MvPolynomial.map s ∘ P) (MvPolynomial.map s ∘ Q) (x+y) w →
      w = u + v) :
    ∃! F : AddMonoid.End (W.map s).toAffine.Point, ∀ x y,
      onGraph (W.map s).toAffine (MvPolynomial.map s ∘ P) (MvPolynomial.map s ∘ Q) x y → F x = y := by
  let E := (W.map s).toAffine
  let : Infinite E.Point := infinite_affine_points E
  obtain ⟨U,hU,f,hf⟩ := specialized_partial_map s W P Q eq nz
  have graph (x : E.Point) (hx : x ∈ U) :
      onGraph E (MvPolynomial.map s ∘ P) (MvPolynomial.map s ∘ Q) x (f x) := by
    obtain ⟨ha,hb⟩ := (hf x).1.mp hx
    exact ⟨ha,hb,(hf x).2 hx⟩
  have add (x : E.Point) (hx : x ∈ U) : ∀ᶠ y in cofinite, f (x+y) = f x + f y := by
    have base : ∀ᶠ y in cofinite, y ∈ U := hU
    have shift : ∀ᶠ y in cofinite, x + y ∈ U := by
      change Set.Finite {y : E.Point | ¬ x + y ∈ U}
      exact hU.preimage ((show Set.InjOn (fun y : E.Point => x + y) Set.univ from
        fun _ _ _ _ h => add_left_cancel h).mono (Set.subset_univ _))
    filter_upwards [base,shift,law x _ (graph x hx)] with y hy hz h
    exact h _ _ (graph y hy) (graph _ hz)
  obtain ⟨F,hF,uniq⟩ := partial_hom_cofinite U hU f add

  refine ⟨F,?_,fun g hg => uniq g (fun x hx => hg x _ (graph x hx))⟩
  intro x y hy
  have hx := (hf x).1.mpr ⟨hy.1,hy.2.1⟩
  refine (hF x hx).trans ?_
  have h := (hf x).2 hx
  apply affineCoords_inj E h.1 hy.2.2.1
  exact funext fun i => (h.2 i).trans (hy.2.2.2 i).symm

end Q484.Crystal


