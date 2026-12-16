import Q484.JointCrystal.CurveKummerGroup
import Q484.JointCrystal.CurveKummerSign
import Q484.JointCrystal.CurveDualBasis
import Q484.JointCrystal.CurveDualFixed
import Q484.Height.ColumnBetti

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

set_option maxHeartbeats 3500000 in
theorem curveKummer_geometric
    (ha : ∀ m : ℕ, m ≠ 0 → Nat.card (killedBy m El) = m ^ 2)
    (E : Matrix (Fin 2) (Fin 2) ℤ)
    (skew : ∀ i j, E i j = -E j i) (unit : IsUnit E.det)
    (l : Nat.Primes) (P : I → W.Point) (tower : Nat.Primes → ℕ → I → El)
    (start : ∀ l j, l.val • tower l 0 j = weierstrassBasePoint W L (P j))
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))

    (e : killedBy l.val El →+ (killedBy l.val El →+ killedBy l.val (Additive Lˣ)))
    (alt : ∀ v, e v v = 0)
    (comparison : (e (PeriodAt l.val l.property.ne_zero (ha _ l.property.ne_zero) (1,0)) (-(PeriodAt l.val l.property.ne_zero (ha _ l.property.ne_zero) (0,1)))).val.toMul⁻¹ = canonicalRoot L l.val l.property.ne_zero ^ (-E 0 1))
    (weil : ∀ (g : (weierstrassKernel W L l.val)) v w, torsionTranslate l.val g (e v w) =
      e (torsionTranslate l.val g v) (torsionTranslate l.val g w))
    (H : PairIndex I → Type) [∀ j, AddCommGroup (H j)]
    [∀ j, DistribMulAction (weierstrassKernel W L l.val) (H j)]
    (incMap : ∀ j, Additive Lˣ →+ H j) (π : ∀ j, H j →+ El)
    (onto : ∀ j, Function.Surjective (π j))
    (inj : ∀ j, Function.Injective (incMap j))
    (hex : ∀ j y, π j y = 0 ↔ ∃ z, incMap j z = y)
    (inc : ∀ (g : weierstrassKernel W L l.val) j z, incMap j (g • z) = g • incMap j z)
    (pr : ∀ (g : weierstrassKernel W L l.val) j y, π j (g • y) = g • π j y)
    (φ : ExtPts ≃+ fibreGroup π)
    (equivariance : letI := fibreGalois π pr
                    ∀ (g : weierstrassKernel W L l.val) y, φ (g • y) = g • φ y)
    (proj : realizedProjection π φ (restrictPoints G (fieldPointArrow K L) R) =
      fun j => weierstrassBasePoint W L (P j))
    (D : ∀ j : PairIndex I, RigidPull l.val (weierstrassBasePoint W L (P j.val.2))
      ⟨tower l 0 j.val.2, start l j.val.2⟩
      (weierstrassKernel_base W L l.val (P j.val.2)) (incMap j) (π j) e)
    (W₀ : WeierstrassCurve.Affine K)
    (c : killedBy l.val (Point (W₀.baseChange L)) ≃+ (ZMod l.val × ZMod l.val))
    (lift : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod l.val), A.det = 1 →
      ∃ g : L ≃ₐ[K] L, ∀ S T,
        (ellipticColumns W l (BasisAt l.val l.property.ne_zero (ha _ l.property.ne_zero)) g S,
          ellipticColumns W₀ l c g T) = (A * S,T))
    (step : ∀ m k i, m.val • tower m (k+1) i = tower m k i)
    (div : Function.Surjective (fun a : El => l.val • a))
    (finiteIndex : 0 < (adelicKummerMap W L P tower start step).range.index)
    (large : (adelicKummerMap W L P tower start step).range.index < l.val)
    (ht : (2 : ZMod l.val) ≠ 0)
    (n : ℤ) (hn : (n : ZMod l.val) ≠ 0)
    (base : ∀ g : curveKernelPair W W₀ L l.val,
      g • (n • restrictPoints G (fieldPointArrow K L) R) =
        n • restrictPoints G (fieldPointArrow K L) R) :
    let r := n • restrictPoints G (fieldPointArrow K L) R
    ∃ (q₀ : ExtPts) (hq₀ : l.val • q₀ = r) (d : killedBy l.val ExtPts ≃+ TorsionCoords I l.val),
      (∀ z, (d z).1 = coordinateKilledBy l.val I
        (BasisAt l.val l.property.ne_zero (ha _ l.property.ne_zero))
        (torsionProjection l.val (realizedProjection π φ) z)) ∧
      (∀ w, d (torsionProjection l.val (realizedInjection π incMap hex φ) w) =
        (0,coordinateKilledBy l.val (PairIndex I) (bettiRoot l.val
          (canonicalRoot L l.val l.property.ne_zero) (canonicalRoot_primitive L l.val l.property.ne_zero)) w)) ∧
      ∀ u v, ∃ g : curveKernelPair W W₀ L l.val, ∀ z, withPureCopies
        (markedInBasis l.val r base (mOneBasis l.val r q₀ hq₀ d)) g z =
          heisenberg ((-E 0 1 : ℤ) : ZMod l.val) (n : ZMod l.val) u v z := by
  let basis := BasisAt l.val l.property.ne_zero (ha _ l.property.ne_zero)
  let ζ := canonicalRoot L l.val l.property.ne_zero
  have hζ := canonicalRoot_primitive L l.val l.property.ne_zero
  let r := restrictPoints G (fieldPointArrow K L) R
  have fixed (g : curveKernelPair W W₀ L l.val) : g • r = r := smul_extendPoints g.val R
  obtain ⟨comm,Q,b,hQ,hpQ,hb,hc⟩ := weierstrassDualBasis W G l P (tower l 0) (start l) R
    basis (bettiRoot l.val ζ hζ) H incMap π onto inj hex inc pr φ equivariance proj W₀
  have hq₀ : l.val • (n • Q) = n • r := by rw [smul_comm l.val n,hQ]
  refine ⟨n • Q,hq₀,b,hb,hc,?_⟩
  obtain ⟨s,hs₀,hs⟩ := curveKummer_sign W W₀ l basis c lift
  have he : ((-E 0 1 : ℤ) : ZMod l.val) ≠ 0 := by
    have diag (i : Fin 2) : E i i = 0 := by
      have hi := skew i i
      omega
    rcases betti_sign E diag skew unit with h | h <;> rw [h] <;> simp
  exact curveKummer_full W W₀ L l.val basis P tower start step div finiteIndex large ht s hs₀ hs
    r Q hQ fixed b (realizedProjection π φ) comm proj hb _ he n hn
    (weierstrassDuality W G E skew unit l P tower start
      (PeriodAt l.val l.property.ne_zero (ha _ l.property.ne_zero))
      (algebraicPeriod_surjective W L exp Λ hexp hinj exactness l.val l.property.ne_zero (ha _ l.property.ne_zero))
      (algebraicPeriod_ker W L exp Λ hexp hinj exactness l.val l.property.ne_zero (ha _ l.property.ne_zero))
      R ζ hζ e alt comparison weil H incMap π onto inj hex inc pr φ equivariance proj D
      Q b hQ hpQ hb hc W₀ fixed) hq₀ base

end
end Q484.JointCrystal
