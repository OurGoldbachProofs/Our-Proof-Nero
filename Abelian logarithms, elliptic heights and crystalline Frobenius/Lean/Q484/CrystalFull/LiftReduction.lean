import Q484.CrystalFull.LiftIntegral

namespace Q484.CrystalFull
open Filter Q484.Crystal MvPolynomial

/-- Agreement on both geometric graphs forces the specified reduction
on every point. The reduction map is a property of the model alone. -/
theorem reduction_from_graphs {R K k : Type*} [CommRing R] [Field K] [Field k]
    [DecidableEq K] [DecidableEq k]
    (f : R →+* K) (inj : Function.Injective f) (red : R →+* k)
    (locality : ∀ t, red t ≠ 0 → IsUnit t)
    (E : WeierstrassCurve K) (D : WeierstrassCurve k)
    [E.toAffine.IsElliptic] [D.toAffine.IsElliptic] [Infinite D.toAffine.Point]
    (r : E.toAffine.Point →+ D.toAffine.Point) (surj : Function.Surjective r)
    (chart : affineReduction f red E.toAffine D.toAffine r)
    (a : AddMonoid.End E.toAffine.Point) (b : AddMonoid.End D.toAffine.Point)
    (T : Bool × Bool → MvPolynomial Bool R)
    (ga : represents E (MvPolynomial.map f ∘ T) a)
    (gb : represents D (MvPolynomial.map red ∘ T) b) :
    ∀ z, r (a z) = b (r z) := by
  let P := fun j => T (false,j)
  let Q := fun j => T (true,j)
  let U := {z | onGraph E.toAffine (MvPolynomial.map f ∘ P) (MvPolynomial.map f ∘ Q) z (a z)}
  let V := {z | onGraph D.toAffine (MvPolynomial.map red ∘ P) (MvPolynomial.map red ∘ Q) z (b z)}
  refine extend_reduction_from_two_opens r surj a b U V ga gb ?_
  intro z hz hv
  have hu : onGraph E.toAffine (MvPolynomial.map f ∘ P) (MvPolynomial.map f ∘ Q) z (a z) := hz
  have hs : onGraph D.toAffine (MvPolynomial.map red ∘ P) (MvPolynomial.map red ∘ Q)
      (r z) (b (r z)) := hv
  obtain ⟨x,hx,hrx⟩ := chart.1 z hs.1
  have integ (j : Bool) : ∃ y : R, affineCoords E.toAffine (a z) j = f y := by
    have nz := hs.2.1 j
    rw [hrx] at nz
    rw [hu.2.2.2 j,hx]
    exact integral_fraction f red locality (P j) (Q j) x nz
  choose y hy using integ
  have hy' : affineCoords E.toAffine (a z) = f ∘ y := funext hy
  obtain ⟨ha,hry⟩ := chart.2 (a z) hu.2.2.1 y hy'
  exact specialize_affine_value f inj red E.toAffine D.toAffine P Q z (a z)
    (r z) (r (a z)) (b (r z)) x y hx hy' hrx hry ha hu hs

end Q484.CrystalFull
