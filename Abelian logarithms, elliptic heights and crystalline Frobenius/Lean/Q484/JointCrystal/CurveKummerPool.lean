import Q484.JointCrystal.CurveKummerGeometric
import Q484.JointCrystal.CurvePure
import Q484.Height.CofiniteCast

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height
open Q484.Geometry WeierstrassCurve.Affine
noncomputable section

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits

variable {K L I : Type} [Field K] [Field L] [Algebra K L] [CharZero L] [IsAlgClosed L]
  [DecidableEq K] [DecidableEq L] [LinearOrder I] [Fintype I]
  (W : WeierstrassCurve.Affine K) [W.IsElliptic]
  (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]

attribute [local instance] cartierFact
local notation "El" => Point (W.baseChange L)
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))


variable [Algebra L ℂ]
  (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
  (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
  (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
local notation "PeriodAt" => algebraicPeriod W L exp Λ hexp hinj exactness
local notation "BasisAt" => algebraicBettiBasis W L exp Λ hexp hinj exactness

open Q484.Crystal

set_option maxHeartbeats 3500000 in
theorem curveKummer_pool
    (ha : ∀ m : ℕ, m ≠ 0 → Nat.card (killedBy m El) = m ^ 2)
    (E : Matrix (Fin 2) (Fin 2) ℤ)
    (skew : ∀ i j, E i j = -E j i) (unit : IsUnit E.det)
    (P : I → W.Point) (tower : Nat.Primes → ℕ → I → El)
    (start : ∀ l j, l.val • tower l 0 j = weierstrassBasePoint W L (P j))
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))

    (H : PairIndex I → Type) [∀ j, AddCommGroup (H j)]
    [∀ l : Nat.Primes, ∀ j, DistribMulAction (weierstrassKernel W L l.val) (H j)]
    (incMap : ∀ j, Additive Lˣ →+ H j) (π : ∀ j, H j →+ El)
    (onto : ∀ j, Function.Surjective (π j))
    (inj : ∀ j, Function.Injective (incMap j))
    (hex : ∀ j y, π j y = 0 ↔ ∃ z, incMap j z = y)
    (inc : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) j z, incMap j (g • z) = g • incMap j z)
    (pr : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) j y, π j (g • y) = g • π j y)
    (φ : ExtPts ≃+ fibreGroup π)
    (equivariance : ∀ l : Nat.Primes, letI := fibreGalois π (pr l)
                    ∀ (g : weierstrassKernel W L l.val) y, φ (g • y) = g • φ y)
    (proj : realizedProjection π φ (restrictPoints G (fieldPointArrow K L) R) =
      fun j => weierstrassBasePoint W L (P j))
    (e : ∀ l : Nat.Primes, killedBy l.val El →+ (killedBy l.val El →+ killedBy l.val (Additive Lˣ)))
    (alt : ∀ l v, e l v v = 0)
    (comparison : ∀ l : Nat.Primes, (e l (PeriodAt l.val l.property.ne_zero (ha _ l.property.ne_zero) (1,0)) (-(PeriodAt l.val l.property.ne_zero (ha _ l.property.ne_zero) (0,1)))).val.toMul⁻¹ = canonicalRoot L l.val l.property.ne_zero ^ (-E 0 1))
    (weil : ∀ l : Nat.Primes, ∀ (g : (weierstrassKernel W L l.val)) v w, torsionTranslate l.val g (e l v w) =
      e l (torsionTranslate l.val g v) (torsionTranslate l.val g w))
    (D : ∀ l : Nat.Primes, ∀ j : PairIndex I, RigidPull l.val (weierstrassBasePoint W L (P j.val.2))
      ⟨tower l 0 j.val.2, start l j.val.2⟩
      (weierstrassKernel_base W L l.val (P j.val.2)) (incMap j) (π j) (e l))
    (W₀ : WeierstrassCurve.Affine K)
    (c : ∀ p : Nat.Primes, killedBy p.val (Point (W₀.baseChange L)) ≃+
      (ZMod p.val × ZMod p.val))
    (r s : (L ≃ₐ[K] L) →* (∀ p : Nat.Primes, (Mat2 ℤ_[p.val])ˣ))
    (image : (IsOpen (Set.range r) ∧ ∀ g h, s g * s h = s h * s g) ∨
      ∃ t : (L ≃ₐ[K] L) →* (∀ p : Nat.Primes, sameDet ℤ_[p.val]),
        IsOpen (Set.range t) ∧ ∀ g p, (t g p).val = (r g p,s g p))
    (hr : ∀ p g, ∀ j : Fin 2,
      ellipticColumn W p (BasisAt p.val p.property.ne_zero (ha _ p.property.ne_zero)) g (if j = 0 then (1,0) else (0,1)) =
        ((glReduction p.val (r g p)).val 0 j,(glReduction p.val (r g p)).val 1 j))
    (hs : ∀ p g, ∀ j : Fin 2,
      ellipticColumn W₀ p (c p) g (if j = 0 then (1,0) else (0,1)) =
        ((glReduction p.val (s g p)).val 0 j,(glReduction p.val (s g p)).val 1 j))
    (step : ∀ m k i, m.val • tower m (k+1) i = tower m k i)
    (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : El => m • a))
    (finiteIndex : 0 < (adelicKummerMap W L P tower start step).range.index)
    (n : ℤ) (hn : n ≠ 0) :
    ∀ᶠ l : Nat.Primes in Filter.cofinite,
      let r := restrictPoints G (fieldPointArrow K L) R
      ∀ (base : ∀ g : curveKernelPair W W₀ L l.val, g • (n • r) = n • r),
      ∃ (q : ExtPts) (hs : l.val • q = n • r) (d : killedBy l.val ExtPts ≃+ TorsionCoords I l.val),
      (∀ z, (d z).1 = coordinateKilledBy l.val I (BasisAt l.val l.property.ne_zero (ha _ l.property.ne_zero))
        (torsionProjection l.val (realizedProjection π φ) z)) ∧
      (∀ w, d (torsionProjection l.val (realizedInjection π incMap hex φ) w) = (0,coordinateKilledBy l.val (PairIndex I)
        (bettiRoot l.val (canonicalRoot L l.val l.property.ne_zero)
          (canonicalRoot_primitive L l.val l.property.ne_zero)) w)) ∧
      ∀ u c, ∃ gaux : curveKernelPair W W₀ L l.val, ∀ z, withPureCopies
        (markedInBasis l.val (n • r) base (mOneBasis l.val (n • r) q hs d)) gaux z =
          heisenberg ((-E 0 1 : ℤ) : ZMod l.val) (n : ZMod l.val) u c z := by
  let idx := (adelicKummerMap W L P tower start step).range.index
  have hfin : ((fun l : Nat.Primes => l.val) ⁻¹' Set.Iic idx).Finite :=
    (Set.finite_Iic idx).preimage Subtype.val_injective.injOn
  filter_upwards [curvePure W W₀ (fun l => BasisAt l.val l.property.ne_zero (ha _ l.property.ne_zero))
    c r s image hr hs, hfin.eventually_cofinite_notMem, cofinite_cast n hn,
    cofinite_cast 2 (by decide)] with l hl large hn' ht
  intro r' base
  have ht' : (2 : ZMod l.val) ≠ 0 := by simpa using ht
  exact curveKummer_geometric W G exp Λ hexp hinj exactness ha E skew unit l P tower start R
    (e l) (alt l) (comparison l) (weil l) H incMap π onto inj hex (inc l) (pr l)
    φ (equivariance l) proj (D l) W₀ (c l) (hl ht') step (div l.val l.property.pos)
    finiteIndex (lt_of_not_ge large) ht' n hn' base

end
end Q484.JointCrystal
