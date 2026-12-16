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


theorem weierstrassDualBasis
    (l : Nat.Primes) (P : I → W.Point) (q : I → El)
    (start : ∀ j, l.val • q j = weierstrassBasePoint W L (P j))
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (basis : killedBy l.val El ≃+ (ZMod l.val × ZMod l.val))
    (root : killedBy l.val (Additive Lˣ) ≃+ ZMod l.val)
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
    (W₀ : WeierstrassCurve.Affine K) :
    letI := weierstrassAction W L
    let i := realizedInjection π incMap hex φ
    let p := realizedProjection π φ
    let r := restrictPoints G (fieldPointArrow K L) R
    (∀ (g : ↥(weierstrassKernel W L l.val ⊓ weierstrassKernel W₀ L l.val)) y,
      p (g • y) = fun j => g.val • p y j) ∧
    ∃ (Q : ExtPts) (b : killedBy l.val ExtPts ≃+ TorsionCoords I l.val),
      l.val • Q = r ∧ p Q = q ∧
      (∀ y, (b y).1 = coordinateKilledBy l.val I basis (torsionProjection l.val p y)) ∧
      (∀ z, b (torsionProjection l.val i z) =
        (0,coordinateKilledBy l.val (PairIndex I) root z)) := by
  letI := weierstrassAction W L
  let i := realizedInjection π incMap hex φ
  let p := realizedProjection π φ
  let r := restrictPoints G (fieldPointArrow K L) R
  obtain ⟨hi,hp,exactness,comm,_,_,_⟩ :=
    fibre_realization π incMap hex φ inj onto pr equivariance
  have divides := splitTorus_divisible (L := L) (J := PairIndex I) l.val l.property.pos
  have hq : l.val • q = p r := (funext start).trans proj.symm
  obtain ⟨Q,hQ,hpQ⟩ := lift_division_point l.val i p hp exactness divides r q hq
  obtain ⟨b,hb,hc⟩ := mixed_torsion_basis l.val i p hi hp exactness divides
    (coordinateKilledBy l.val (PairIndex I) root) (coordinateKilledBy l.val I basis)
  refine ⟨?_,Q,b,hQ,hpQ,hb,hc⟩
  intro g y
  exact comm ⟨g.val,g.property.1⟩ y

end
end Q484.JointCrystal
