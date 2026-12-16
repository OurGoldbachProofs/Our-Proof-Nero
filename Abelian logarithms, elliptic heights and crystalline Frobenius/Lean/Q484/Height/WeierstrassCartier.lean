import Q484.Height.CartierImage
import Q484.Height.WeierstrassOpen
import Q484.Height.WeierstrassUnits
import Q484.Geometry.Galois

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry WeierstrassCurve.Affine
noncomputable section

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits

variable {K L I : Type} [Field K] [Field L] [Algebra K L] [CharZero L] [IsAlgClosed L]
  [DecidableEq K] [DecidableEq L] [LinearOrder I] [Fintype I]
  (W : WeierstrassCurve.Affine K) [W.IsElliptic]
  (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]

local instance cartierFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
local notation "El" => Point (W.baseChange L)
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))


/-- The mixed group scheme and the dual elliptic curve are over K.
The marking is a K-point. The Galois group used here is the subgroup
fixing every geometric ℓ-torsion point on the Weierstrass curve. -/
theorem weierstrass_cartier_image
    (P : I → W.Point) (tower : Nat.Primes → ℕ → I → El)
    (start : ∀ l j, l.val • tower l 0 j = weierstrassBasePoint W L (P j))
    (step : ∀ l k j, l.val • tower l (k+1) j = tower l k j)
    (ho : letI : TopologicalSpace El := ⊥
          IsOpen ((adelicKummerMap W L P tower start step).range : Set (adelicTate I El))) :
    ∀ᶠ l : Nat.Primes in Filter.cofinite, ∀
    (i : (PairIndex I → Additive Lˣ) →+ ExtPts) (p : ExtPts →+ (I → El))
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (exactness : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (comm : ∀ (g : (weierstrassKernel W L l.val)) y, p (g • y) = g • p y)
    (basis : killedBy l.val El ≃+ (ZMod l.val × ZMod l.val))
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (proj : p (restrictPoints G (fieldPointArrow K L) R) =
      fun j => weierstrassBasePoint W L (P j))
    (root : (killedBy l.val (Additive Lˣ)) ≃+ ZMod l.val)
    (n : ℤ) (hn : (n : ZMod l.val) ≠ 0) (ht : (2 : ZMod l.val) ≠ 0)
    (e : killedBy l.val El →+ (killedBy l.val El →+ killedBy l.val (Additive Lˣ)))
    (alt : ∀ v, e v v = 0) (perfect : ∀ v, (∀ w, e v w = 0) → v = 0)
    (weil : ∀ (g : (weierstrassKernel W L l.val)) v w, torsionTranslate l.val g (e v w) =
      e (torsionTranslate l.val g v) (torsionTranslate l.val g w))
    (pair : ∀ j : PairIndex I, killedBy l.val ExtPts →+
      (MarkedDivision l.val (weierstrassBasePoint W L (P j.val.2)) → killedBy l.val (Additive Lˣ)))
    (add : ∀ j y, ∀ a b : DivisionRep l.val (weierstrassBasePoint W L (P j.val.2)),
      pair j y (Quotient.mk _ (addDivisionRep l.val _ a b)) =
        pair j y (Quotient.mk _ a) + pair j y (Quotient.mk _ b))
    (restrict : ∀ j y t, pair j y (dualPureClass l.val _ t) =
      e (pureAt l.val j.val.1 (torsionProjection l.val p y)) t)
    (toric : ∀ j z, pair j (torsionProjection l.val i z)
      (dualLiftClass l.val _ (tower l 0 j.val.2) (start l j.val.2)) = -pureAt l.val j z)
    (equiv : ∀ (g : (weierstrassKernel W L l.val)) j y d, pair j (torsionTranslate l.val g y)
      (markedTranslate l.val _ (weierstrassKernel_base W L l.val (P j.val.2)) g d) =
        torsionTranslate l.val g (pair j y d))
    (div : Function.Surjective (fun a : El => l.val • a)),
    let r := restrictPoints G (fieldPointArrow K L) R
    ∃ (Q : ExtPts) (b : killedBy l.val ExtPts ≃+ TorsionCoords I l.val)
      (hs : l.val • (n • Q) = n • r) (fixed' : ∀ g : (weierstrassKernel W L l.val), g • (n • r) = n • r),
      l.val • Q = r ∧ p Q = tower l 0 ∧
      (∀ y, (b y).1 = coordinateKilledBy l.val I basis (torsionProjection l.val p y)) ∧
      (∀ z, b (torsionProjection l.val i z) =
        (0,coordinateKilledBy l.val (PairIndex I) root z)) ∧
      ∀ (v : I → ZMod l.val × ZMod l.val) (c : PairIndex I → ZMod l.val), ∃ g : (weierstrassKernel W L l.val),
        ∀ y, withPureCopies (markedInBasis l.val (n • r) fixed'
          (mOneBasis l.val (n • r) (n • Q) hs b)) g y =
          heisenberg (root (e (basis.symm (1,0)) (basis.symm (0,1))))
            (n : ZMod l.val) v c y := by
  filter_upwards [weierstrassKummer_of_open W L P tower start step ho] with l hl
  intro i p hi hp exactness comm basis R proj root n hn ht e alt perfect weil pair add restrict toric equiv div r
  have fixed (g : (weierstrassKernel W L l.val)) : g • r = r := smul_extendPoints g.val R
  exact cartier_image l.val i p hi hp exactness comm root basis r
    (fun j => weierstrassBasePoint W L (P j)) (tower l 0) proj (start l) fixed
    (fun j => weierstrassKernel_base W L l.val (P j)) n hn ht e alt perfect weil pair
    add restrict toric equiv (fun g y hy => weierstrassKernel_torsion W L l.val ⟨y,hy⟩ g)
    (weierstrassKummer W L l.val basis P (tower l 0) (start l))
    (hl basis div)
    (weierstrassKummer_diff W L l.val basis P (tower l 0) (start l))

end
end Q484.Height
