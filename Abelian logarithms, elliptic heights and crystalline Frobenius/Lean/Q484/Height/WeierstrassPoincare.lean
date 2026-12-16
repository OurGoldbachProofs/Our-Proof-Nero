import Q484.Height.FibreRealization
import Q484.Height.WeierstrassCartier
import Q484.Height.SectionCharacter
import Q484.Height.BettiCompare
import Q484.Height.RigidPull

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

attribute [local instance] cartierFact
local notation "El" => Point (W.baseChange L)
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))


/-- The actual division tower and the rigidified pullbacks determine the
Cartier pairing on marked classes, and the lattice comparison fixes
one integral orientation before choosing the auxiliary prime.
For the complement of the zero section of O(D), the coordinate of
a fixed vector is the inverse of the frame, hence the inverse in
the comparison with Milne, §16, Example 16.3. The divisor [O]−[−P]
is the negative of the polarization of O([O]) in Milne §10, so the
second argument in that comparison also changes sign. -/
theorem weierstrass_poincare_image
    (E : Matrix (Fin 2) (Fin 2) ℤ)
    (skew : ∀ i j, E i j = -E j i) (unit : IsUnit E.det)
    (P : I → W.Point) (tower : Nat.Primes → ℕ → I → El)
    (start : ∀ l j, l.val • tower l 0 j = weierstrassBasePoint W L (P j))
    (step : ∀ l k j, l.val • tower l (k+1) j = tower l k j)
    (ho : letI : TopologicalSpace El := ⊥
          IsOpen ((adelicKummerMap W L P tower start step).range : Set (adelicTate I El))) :
    ((-E 0 1 = 1 ∨ -E 0 1 = -1) ∧
    ∀ᶠ l : Nat.Primes in Filter.cofinite, ∀
    (period : ℤ × ℤ →+ killedBy l.val El)
    (surj : Function.Surjective period)
    (ker : ∀ z : ℤ × ℤ, period z = 0 ↔ ∃ w : ℤ × ℤ, z = l.val • w)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (ζ : Lˣ) (hζ : IsPrimitiveRoot ζ l.val)
    (n : ℤ) (hn : (n : ZMod l.val) ≠ 0) (ht : (2 : ZMod l.val) ≠ 0)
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
    (div : Function.Surjective (fun a : El => l.val • a)),
    let i := realizedInjection π incMap hex φ
    let p := realizedProjection π φ
    let r := restrictPoints G (fieldPointArrow K L) R
    ∃ (Q : ExtPts) (b : killedBy l.val ExtPts ≃+ TorsionCoords I l.val)
      (hs : l.val • (n • Q) = n • r) (fixed' : ∀ g : (weierstrassKernel W L l.val), g • (n • r) = n • r),
      l.val • Q = r ∧ p Q = tower l 0 ∧
      (∀ y, (b y).1 = coordinateKilledBy l.val I (bettiBasis l.val period surj ker) (torsionProjection l.val p y)) ∧
      (∀ z, b (torsionProjection l.val i z) =
        (0,coordinateKilledBy l.val (PairIndex I) (bettiRoot l.val ζ hζ) z)) ∧
      ∀ (v : I → ZMod l.val × ZMod l.val) (c : PairIndex I → ZMod l.val), ∃ g : (weierstrassKernel W L l.val),
        ∀ y, withPureCopies (markedInBasis l.val (n • r) fixed'
          (mOneBasis l.val (n • r) (n • Q) hs b)) g y =
          heisenberg ((-E 0 1 : ℤ) : ZMod l.val) (n : ZMod l.val) v c y) := by
  have diag : ∀ j, E j j = 0 := fun j => by have h := skew j j; omega
  refine ⟨betti_sign E diag skew unit, ?_⟩
  filter_upwards [weierstrass_cartier_image W G P tower start step ho] with l hl
  intro period surj ker R ζ hζ n hn ht e alt comparison weil
    H groupH actionH incMap π onto inj hex inc pr φ equivariance proj D div i p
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
  have result := hl i p hi hp exactness comm (bettiBasis l.val period surj ker)
    R proj (bettiRoot l.val ζ hζ) n hn ht e alt perfect weil pair add restrict toric equiv div
  rw [orientation] at result
  exact result

end
end Q484.Height
