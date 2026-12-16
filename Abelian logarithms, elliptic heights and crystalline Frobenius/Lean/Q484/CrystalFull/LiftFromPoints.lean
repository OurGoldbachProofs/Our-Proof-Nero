import Q484.CrystalFull.LiftPrimitive
import Q484.Crystal.InfPoints

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing Filter MvPolynomial

/-- Pointwise reduction plus rationality in characteristic zero gives a
single integral graph for both fibres. No extension of a morphism to
an integral scheme is used. -/
theorem integral_graph_of_point_reduction {K : Type*} [Field K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (E : WeierstrassCurve K) [E.IsElliptic] [Infinite E.toAffine.Point]
    (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
    (r : E.toAffine.Point →+ D.toAffine.Point) (surj : Function.Surjective r)
    (chart : affineReduction B.toSubring.subtype (residue B) E.toAffine D.toAffine r)
    (a : AddMonoid.End E.toAffine.Point) (b : AddMonoid.End D.toAffine.Point)
    (comm : ∀ z, r (a z) = b (r z))
    (finite : ∀ᶠ y in cofinite, b y ≠ 0)
    (T : Bool × Bool → MvPolynomial Bool K) (gen : represents E T a) :
    ∃ U : Bool × Bool → MvPolynomial Bool B,
      represents E (MvPolynomial.map B.toSubring.subtype ∘ U) a ∧
      represents D (MvPolynomial.map (residue B) ∘ U) b := by
  unfold represents at gen
  have hv (j : Bool) : ∀ᶠ z in cofinite, eval (affineCoords E.toAffine z) (T (true,j)) ≠ 0 ∧
      affineCoords E.toAffine (a z) j =
        eval (affineCoords E.toAffine z) (T (false,j)) / eval (affineCoords E.toAffine z) (T (true,j)) := by
    filter_upwards [gen] with z hz
    exact ⟨hz.2.1 j,hz.2.2.2 j⟩
  choose p q hg prim using fun j => primitive_coordinate B E.toAffine D.toAffine
    (T (false,j)) (T (true,j)) (fun z => affineCoords E.toAffine (a z) j) (hv j)
  have ho : ∀ᶠ y in cofinite, y ∈ affineOpen D.toAffine ∧ b y ∈ affineOpen D.toAffine :=
    (show ∀ᶠ y in cofinite, y ∈ affineOpen D.toAffine from affineOpen_finite _).and finite
  have hs (j : Bool) := crossed_reduction (R := ↥B) B.toSubring.subtype Subtype.val_injective
    (residue B) E.toAffine D.toAffine r surj chart a b comm ho (p j) (q j) j
    ((hg j).mono fun _ h => h.2)
  have good (j : Bool) := denominator_of_primitive (fun z => affineCoords D.toAffine (b z) j)
    (fun z => eval (affineCoords D.toAffine z) (MvPolynomial.map (residue B) (p j)))
    (fun z => eval (affineCoords D.toAffine z) (MvPolynomial.map (residue B) (q j)))
    (hs j) (prim j)
  refine ⟨fun j => if j.1 then q j.2 else p j.2,?_,?_⟩
  · unfold represents
    filter_upwards [gen,Filter.eventually_all.mpr hg] with z hz hall
    exact ⟨hz.1,fun j => (hall j).1,hz.2.2.1,fun j => (eq_div_iff (hall j).1).mpr (hall j).2⟩
  · unfold represents
    filter_upwards [ho,Filter.eventually_all.mpr good] with z hz hall
    exact ⟨hz.1,fun j => (hall j).1,hz.2,fun j => (hall j).2⟩

end Q484.CrystalFull
