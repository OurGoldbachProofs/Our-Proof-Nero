import Q484.JointCrystal.CurveDual
import Q484.Height.FibreRealization
import Q484.Height.WeierstrassCartier
import Q484.Height.SectionCharacter
import Q484.Height.BettiCompare
import Q484.Height.RigidPull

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


theorem weierstrassDuality
    (E : Matrix (Fin 2) (Fin 2) ℤ)
    (skew : ∀ i j, E i j = -E j i) (unit : IsUnit E.det)
    (l : Nat.Primes) (P : I → W.Point) (tower : Nat.Primes → ℕ → I → El)
    (start : ∀ l j, l.val • tower l 0 j = weierstrassBasePoint W L (P j))
    (period : ℤ × ℤ →+ killedBy l.val El)
    (surj : Function.Surjective period)
    (ker : ∀ z : ℤ × ℤ, period z = 0 ↔ ∃ w : ℤ × ℤ, z = l.val • w)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (ζ : Lˣ) (hζ : IsPrimitiveRoot ζ l.val)

    (e : killedBy l.val El →+ (killedBy l.val El →+ killedBy l.val (Additive Lˣ)))
    (alt : ∀ v, e v v = 0)
    (comparison : (e (period (1,0)) (-(period (0,1)))).val.toMul⁻¹ = ζ ^ (-E 0 1))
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
    (Q : ExtPts) (b : killedBy l.val ExtPts ≃+ TorsionCoords I l.val)
    (hQ : l.val • Q = restrictPoints G (fieldPointArrow K L) R)
    (hpQ : realizedProjection π φ Q = tower l 0)
    (hb : ∀ y, (b y).1 = coordinateKilledBy l.val I (bettiBasis l.val period surj ker)
      (torsionProjection l.val (realizedProjection π φ) y))
    (hc : ∀ z, b (torsionProjection l.val (realizedInjection π incMap hex φ) z) =
      (0,coordinateKilledBy l.val (PairIndex I) (bettiRoot l.val ζ hζ) z))
    (W₀ : WeierstrassCurve.Affine K)
    (fixed : ∀ g : ↥(weierstrassKernel W L l.val ⊓ weierstrassKernel W₀ L l.val),
      g • restrictPoints G (fieldPointArrow K L) R = restrictPoints G (fieldPointArrow K L) R)
    (g : ↥(weierstrassKernel W L l.val ⊓ weierstrassKernel W₀ L l.val))
    (z : killedBy l.val ExtPts) (j : PairIndex I)
    (x : ZMod l.val) (w : ZMod l.val × ZMod l.val) :
    characterPair ((-E 0 1 : ℤ) : ZMod l.val) j (b (torsionTranslate l.val g z)) x
      (w + x • (b (divisionCocycle l.val _ Q hQ fixed g)).1 j.val.2) =
      characterPair ((-E 0 1 : ℤ) : ZMod l.val) j (b z) x w := by
  let i := realizedInjection π incMap hex φ
  let p := realizedProjection π φ
  let r := restrictPoints G (fieldPointArrow K L) R
  let f := realizedComponent π φ
  obtain ⟨hi,hp,exactness,comm,first,tor,act⟩ :=
    fibre_realization π incMap hex φ inj onto pr equivariance
  rw [map_neg] at comparison
  change ((e (period (1,0)) (period (0,1))).val.toMul⁻¹)⁻¹ = _ at comparison
  rw [inv_inv] at comparison
  obtain ⟨perfect,orientation⟩ :=
    betti_compare E skew unit l.val period surj ker ζ hζ e alt comparison
  obtain ⟨pair,add,restrict,toric,equiv⟩ := sectionCharacter l.val
    (fun j => weierstrassBasePoint W L (P j)) H f i p incMap π (tower l 0) (start l)
    (fun j => weierstrassKernel_base W L l.val (P j)) e first tor act inj hex
    (fun j => (D j).sectionMap) (fun j => (D j).right) inc pr weil
    (fun g j => (D j).transport g)
  have fix (a : weierstrassKernel W L l.val) : a • r = r := smul_extendPoints a.val R
  let a : weierstrassKernel W L l.val := ⟨g.val,g.property.1⟩
  exact curveDuality l.val i p hi hp exactness comm (bettiRoot l.val ζ hζ)
    (bettiBasis l.val period surj ker) r (fun t => weierstrassBasePoint W L (P t))
    (tower l 0) proj (start l) fix (fun t => weierstrassKernel_base W L l.val (P t))
    e alt perfect weil pair add restrict toric equiv
    (fun u y hy => weierstrassKernel_torsion W L l.val ⟨y,hy⟩ u)
    Q hQ hpQ b hb hc (-E 0 1) orientation a z j x w

end
end Q484.JointCrystal
