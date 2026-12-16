import Q484.CrystalFull.LiftField
import Q484.Crystal.GraphExtension

namespace Q484.CrystalFull
open Filter Q484.Crystal

/-- Agreement with the specified endomorphism on a dense affine open.
The graph is tested on geometric points, not just points of a finite field. -/
def represents {k : Type*} [Field k] [DecidableEq k] (E : WeierstrassCurve k) [E.toAffine.IsElliptic]
    (T : Bool × Bool → MvPolynomial Bool k)
    (a : AddMonoid.End E.toAffine.Point) : Prop :=
  ∀ᶠ x in cofinite, onGraph E.toAffine (fun j => T (false,j)) (fun j => T (true,j)) x (a x)

theorem same_endomorphism {k : Type*} [Field k] [DecidableEq k] (E : WeierstrassCurve k)
    [E.toAffine.IsElliptic] [Infinite E.toAffine.Point]
    (T : Bool × Bool → MvPolynomial Bool k)
    (a b : AddMonoid.End E.toAffine.Point)
    (ha : represents E T a) (hb : represents E T b)
    :
    a = b := by
  have eq : ∀ᶠ x in cofinite, a x = b x := by
    unfold represents at ha hb
    filter_upwards [ha,hb] with x hx hy
    exact affineCoords_inj E.toAffine hx.2.2.1 hy.2.2.1 (funext fun j =>
      (hx.2.2.2 j).trans (hy.2.2.2 j).symm)
  apply AddMonoidHom.ext
  intro x
  have shift : ∀ᶠ y in cofinite, a (x+y) = b (x+y) := by
    change Set.Finite {y : E.toAffine.Point | ¬ a (x+y) = b (x+y)}
    have fin : Set.Finite {y : E.toAffine.Point | ¬ a y = b y} := eq
    exact fin.preimage ((show Set.InjOn (fun y => x + y) Set.univ from
      fun _ _ _ _ h => add_left_cancel h).mono (Set.subset_univ _))
  obtain ⟨y,hy,hxy⟩ := (eq.and shift).exists
  rw [map_add,map_add,hy] at hxy
  exact add_right_cancel hxy

end Q484.CrystalFull

