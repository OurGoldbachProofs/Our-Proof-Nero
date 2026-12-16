import Q484.JointCrystal.CurveBertrandProduct
import Q484.JointCrystal.CurveComplexPresentation
import Q484.JointCrystal.CurveBertrand
import Q484.JointCrystal.CurveInfinite
import Q484.JointCrystal.CurveFieldBounded
import Q484.JointCrystal.CurveKernelIndependence
import Q484.JointCrystal.CurveWeilPerfect
import Q484.JointCrystal.CurveRigidGeometry
import Q484.JointCrystal.CurveDivisionLift
import Q484.JointCrystal.CurvePureIndex
import Q484.JointCrystal.CurveKummerScheme
import Q484.JointCrystal.CurveFieldPool
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height Q484.Division
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits
open Filter

variable {I K L : Type} [LinearOrder I] [Fintype I]
  [Field K]  [Field L] [Algebra K L] [IsGalois K L] [CharZero K] 
  [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  [CharZero L] [DecidableEq K] (W W₀ : WeierstrassCurve.Affine K) [W.IsElliptic]
  [Algebra K ℂ] [IsScalarTower K L ℂ]
  (reference : CurvePresentation W₀ L) (moving : CurvePresentation W L)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
  [LocallyOfFiniteType G.hom]

local notation "d₀" => reference.betti
local notation "d₁" => moving.betti
local notation "B" => moving.A.variety
local notation "B₀" => reference.A.variety
local notation "b₀" => reference.b
local notation "b₁" => moving.b

local notation "El" => Point (W.baseChange L)
local notation "BaseCoord" => moving.betti.basis
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))

local instance fieldsPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩

set_option maxHeartbeats 4000000 in
theorem actual_curve_fields (k : ℕ) (n : ℤ) (hn : n ≠ 0)
    (E : Matrix (Fin 2) (Fin 2) ℤ)
    (skew : ∀ i j, E i j = -E j i) (unit : IsUnit E.det)
    (P : I → W.Point)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))

    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B)
    (u : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback u v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (hb₀ : letI := weierstrassAction W₀ L
           ∀ (g : L ≃ₐ[K] L) y, b₀ (g • y) = g • b₀ y)
    (hb₁ : letI := weierstrassAction W L
           ∀ (g : L ≃ₐ[K] L) y, b₁ (g • y) = g • b₁ y)
    (incMap : ∀ j, Additive Lˣ →+ schemePoints (S j) (Over.mk (fieldSpecMap K L)))
    (onto : ∀ j, Function.Surjective (moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))))
    (inj : ∀ j, Function.Injective (incMap j))
    (hex : ∀ j y, b₁ (mapFieldPoints (L := L) (f j) y) = 0 ↔ ∃ z, incMap j z = y)
    (inc : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) j z, incMap j (g • z) = g • incMap j z)
    (proj : ((fun k => b₁ (mapFieldPoints (u ≫ Pi.π (fun _ : I => B) k)
      (restrictPoints G (fieldPointArrow K L) R)))) =
      fun j => weierstrassBasePoint W L (P j))
    (e : ∀ l : Nat.Primes, killedBy l.val El →+ (killedBy l.val El →+ killedBy l.val (Additive Lˣ)))
    (alt : ∀ l v, e l v v = 0)
    (comparison : ∀ l : Nat.Primes, ∀ (x y : killedBy l.val El),
      x.val = (periodTower W L moving.betti.exp moving.betti.Λ moving.betti.hexp moving.betti.hinj moving.betti.exactness moving.betti.ha).val l 0 0 →
      y.val = (periodTower W L moving.betti.exp moving.betti.Λ moving.betti.hexp moving.betti.hinj moving.betti.exactness moving.betti.ha).val l 0 1 →
      algebraMap L ℂ (((e l x y).val.toMul) : L) =
        Complex.exp (2 * Real.pi * Complex.I * ((-E 0 1 : ℤ) : ℂ) / l.val))
    (weil : ∀ l : Nat.Primes, ∀ (g : (weierstrassKernel W L l.val)) v w, torsionTranslate l.val g (e l v w) =
      e l (torsionTranslate l.val g v) (torsionTranslate l.val g w))
    (D : ∀ l : Nat.Primes, ∀ j : PairIndex I, CurveRigidGeometry l.val (weierstrassBasePoint W L (P j.val.2))
      ⟨moving.tower P l 0 j.val.2, moving.start P l j.val.2⟩
      (weierstrassKernel_base W L l.val (P j.val.2)) (incMap j) (moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))) (e l))

    (pairings : ∀ (p : Nat.Primes) (n : ℕ), PerfectWeil W L (p.val^n) ∧ PerfectWeil W₀ L (p.val^n))
    (image : (moving.betti.tate.range.FiniteIndex ∧
      ∃ A : ∀ p : Nat.Primes, Mat2 ℚ_[p.val],
        (∀ (p : Nat.Primes) (t : ℚ_[p.val]), A p ≠ t • (1 : Mat2 ℚ_[p.val])) ∧
        ∀ p g, A p * (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (reference.betti.tate g p).val =
          (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (reference.betti.tate g p).val * A p) ∨
      (moving.betti.sameDetTate d₀ (moving.betti.weilDetOfPerfect d₀ pairings)).range.FiniteIndex)
    (H : AddSubgroup (I → El))
    (indep : LinearIndependent ℤ P)
    (multiple : ∃ m : ℕ, 0 < m ∧ m • (fun i => weierstrassBasePoint W L (P i)) ∈ H)
    (maps : AddSubgroup ((I → El) →+ El))
    (rowProj : ∀ i, detectorProjection i ∈ maps)
    (nonCM : ∀ f ∈ maps, ∀ i : I, ∃ n : ℤ, ∀ z : El, f (Pi.single i z) = n • z)
    (complement : H ≠ ⊤ → ∃ (D : AddSubgroup (I → El)) (n : ℕ)
      (u : (I → El) →+ (H × D)), 0 < n ∧
      (∀ (a : H) (b : D), u ((a : I → El) + (b : I → El)) = n • (a,b)) ∧
      ∀ i : I, ((detectorProjection i).comp H.subtype).comp
        ((AddMonoidHom.fst H D).comp u) ∈ maps)
    (relative : letI : TopologicalSpace El := ⊥
                ∃ V : Set (adelicTate I El), IsOpen V ∧
                  ((adelicKummerMap W L P (moving.tower P) (moving.start P) (moving.step P)).range : Set (adelicTate I El)) =
                    V ∩ {x | ∀ l n, x.val l n ∈ H})
    (N : ℕ → ℕ) [∀ t, NeZero (N t)]
    (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (y : ℕ → ℕ) (hy : Tendsto y atTop atTop)
    (lower : ∀ᶠ t in atTop, ∀ p ∈ pool t, y t ≤ p)
    (hd : ∀ t, ∀ p : ↥(pool t), p.val ∣ N t) :
    ∃ M : ℕ → IntermediateField K L, (∀ t, FiniteDimensional K (M t)) ∧
      (∀ t, Normal K (M t)) ∧
      (∀ t, Module.finrank K (M t) ≤ N t ^ (Fintype.card (Col I (PairIndex I)) ^ 2 +
        Fintype.card (Col I (PairIndex I)) + 1 + 7 + 7)) ∧
      (∃ Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))),
        ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R) ∧
      (∀ X : ℕ → ExtPts, (∀ t, N t • X t = restrictPoints G (fieldPointArrow K L) R) →
        ∃ Y : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))),
          (∀ t, N t • Y t = restrictPoints G (fieldPointArrow K (M t)) R) ∧
          (∀ t, towerPoints K (M t) L G (Y t) = X t)) ∧
      ∀ (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
        (hQ : ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R),
        (∀ t, (M t).fixingSubgroup = divStabilizer K L (N t) (towerPoints K (M t) L G (Q t)) ⊓
          divStabilizer K L (N t) (0 : fieldRows B₀ L) ⊓ divStabilizer K L (N t) (0 : fieldRows B L)) ∧
        CurveBases G B B₀ I k (-E 0 1) R (fun t => ↥(M t)) N Q hQ pool hd
      (let π := fun j => moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
       let φ := (schemeFibreEquiv (L := L) f u v sq).trans
         (fibreChange b₁ (fun j => mapFieldPoints (L := L) (f j)))
       BettiMatch W W₀ d₀ d₁ G B B₀ (fun t => ↥(M t)) N b₀ b₁
         (realizedInjection π incMap hex φ) (realizedProjection π φ)) := by
  let π := fun j => moving.b.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
  let φ := (schemeFibreEquiv (L := L) f u v sq).trans
    (fibreChange b₁ (fun j => mapFieldPoints (L := L) (f j)))
  have hi : Function.Injective (realizedInjection π incMap hex φ) :=
    φ.symm.injective.comp (fibreInjection_injective π incMap hex inj)
  have hπ : Function.Surjective (realizedProjection π φ) :=
    (fibreProjection_surjective π onto).comp φ.surjective
  have he : ∀ y, realizedProjection π φ y = 0 ↔ ∃ z, realizedInjection π incMap hex φ z = y := by
    intro y
    change fibreProjection π (φ y) = 0 ↔ ∃ z, φ.symm (fibreInjection π incMap hex z) = y
    rw [fibre_exact π incMap hex]
    apply exists_congr
    intro z
    constructor
    · intro h
      rw [h, φ.symm_apply_apply]
    · intro h
      exact (φ.apply_symm_apply _).symm.trans (congrArg φ h)
  obtain ⟨M,hM,hnorm,hD,Q,hQ,ontoG,ontoB,ontoC,hker⟩ :=
    curve_field_pool_bounded W W₀ d₀ d₁ G B B₀ N R (realizedInjection π incMap hex φ)
      (realizedProjection π φ) hi hπ he moving.div b₀ b₁
  letI : ∀ t, Normal K (M t) := hnorm
  refine ⟨M,hM,hnorm,hD,⟨Q,hQ⟩,
    curve_division_sequence G (fun t => ↥(M t)) N R Q hQ ontoG,?_⟩
  intro Y hY
  refine ⟨?_,?_⟩
  · intro t
    rw [hker t,curve_kernel_independent (K := K) (L := L) (N t) (towerPoints K (M t) L G)
      (Q t) (Y t) ((hQ t).trans (hY t).symm)]
  have opened := curveImageOfIndex moving.betti.tate reference.betti.tate
    (moving.betti.sameDetImage d₀ (moving.betti.weilDetOfPerfect d₀ pairings) image)
  have ho := curve_bertrand_product W P (moving.tower P) (moving.start P) (moving.step P)
    H indep multiple moving.div maps rowProj nonCM complement relative
  letI : Infinite El := moving.betti.infinite
  exact curveKummer_scheme W W₀ d₀ d₁ G B B₀ k n hn E skew unit P (moving.tower P) (moving.start P) R
    f u v sq b₀ b₁ hb₀ hb₁ incMap onto inj hex inc proj e alt comparison weil (fun l j => (D l j).toFrame) moving.betti.tate reference.betti.tate
    opened moving.betti.tate_compare reference.betti.tate_compare (moving.step P) moving.div ho (fun t => ↥(M t)) N Y hY ontoG ontoB ontoC pool y hy lower hd

end Q484.JointCrystal
