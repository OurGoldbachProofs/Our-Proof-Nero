import Q484.HeightFull.TowerDivision
import Q484.HeightFull.CartierStage
import Q484.HeightFull.PurePool
open CategoryTheory.Limits
open Filter Q484.Criterion
open scoped Classical
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits cartierFact
variable {I K L : Type} [LinearOrder I] [Fintype I]
  [Field K] [NumberField K] [DecidableEq K] [Field L] [CharZero L] [Algebra K L] 
   [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  (W : WeierstrassCurve.Affine K) [W.IsElliptic]
  (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
  (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
  (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

local notation "El" => Point (W.baseChange L)
local notation "BaseCoord" => algebraicBettiBasis W L exp Λ hexp hinj exactness
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))
open Q484.JointCrystal
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem simultaneous_stage
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ El)
    (hb : letI := weierstrassAction W L
          ∀ (g : L ≃ₐ[K] L) y, identify (g • y) = g • identify y)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (n : ℤ) (nonzero : n ≠ 0)
    (E : Matrix (Fin 2) (Fin 2) ℤ)
    (skew : ∀ i j, E i j = -E j i) (unit : IsUnit E.det)
    (P : I → W.Point)
    (i : (PairIndex I → Additive Lˣ) →+ ExtPts) (p : ExtPts →+ (I → El))
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (exactnessExt : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (comm : ∀ l : Nat.Primes, ∀ (g : (weierstrassKernel W L l.val)) y, p (g • y) = g • p y)
    (proj : p (restrictPoints G (fieldPointArrow K L) R) =
      fun j => weierstrassBasePoint W L (P j))
    (ho : letI : TopologicalSpace El := ⊥
          let div := divisionOfPeriods W exp Λ hexp hinj exactness
          IsOpen ((adelicKummerMap W L P (markedDivisionTower W P div)
            (markedDivisionTower_start W P div) (markedDivisionTower_step W P div)).range : Set (adelicTate I El)))
    (duality : let div := divisionOfPeriods W exp Λ hexp hinj exactness
               let tower := markedDivisionTower W P div
               let start := markedDivisionTower_start W P div
               let ha := torsionCountOfPeriods W exp Λ hexp hinj exactness
               ∀ᶠ l : Nat.Primes in Filter.cofinite,
    ∃
    (e : killedBy l.val El →+ (killedBy l.val El →+ killedBy l.val (Additive Lˣ)))
    (alt : ∀ v, e v v = 0)
    (comparison : ∀ (x y : killedBy l.val El),
      x.val = (periodTower W L exp Λ hexp hinj exactness ha).val l 0 0 →
      y.val = (periodTower W L exp Λ hexp hinj exactness ha).val l 0 1 →
      algebraMap L ℂ ((e x y).val.toMul : L) =
        Complex.exp (2 * Real.pi * Complex.I * ((-E 0 1 : ℤ) : ℂ) / l.val))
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
    , ∀ (g : weierstrassKernel W L l.val) j y d, pair j (torsionTranslate l.val g y)
      (markedTranslate l.val _ (weierstrassKernel_base W L l.val (P j.val.2)) g d) =
        torsionTranslate l.val g (pair j y d))
    (r₀ : ℕ) (w : Col I (PairIndex I) → ℂ) (H : ℕ → ℕ → ℤ) (ε : ℕ → ℕ → ℝ)
    (j l : ℕ → ℕ) (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (hH : ∀ᶠ t in atTop, ∀ i < j t, H t i ≤ (2:ℤ)^(l t))
    (hpPool : ∀ᶠ t in atTop, (pool t).Nonempty)
    (many : ∀ q : ℕ, ∀ᶠ t in atTop,
      2*(q + l t * (Fintype.card (MarkWord I (PairIndex I) (2*r₀))+1)) ≤ (pool t).card)

    [Algebra.IsAlgebraic K L]
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]
    (ground : ℕ → IntermediateField K L) [∀ t, FiniteDimensional K (ground t)]
    {N q : ℕ → ℕ} [∀ t, NeZero (N t)]
    (hq : ∀ t, q t ∣ N t) (hd : ∀ t, ∀ p : ↥(pool t), p.val ∣ N t)
    (base : MarkWord I (PairIndex I) (2*r₀))
    (y : ℕ → ℕ) (hy : Tendsto y atTop atTop)
    (r u : ℕ → ℕ) (b x D : ℕ → ℝ) (c a : ℝ)
    (hc : 0 < c) (haPos : 0 < a) (hD : Tendsto D atTop atTop)
    (bounds : ∀ᶠ t in atTop, 0 < r t ∧ 0 < y t ∧ ∀ p ∈ pool t, y t ≤ p)
    (budget : ∀ᶠ t in atTop, 8 * (r t * u t) ≤ (pool t).card ∧
      (∀ p ∈ pool t, b t ≤ 1 / (p:ℝ)) ∧ 0 ≤ x t ∧ x t ≤ 1 ∧
      x t ≤ u t * b t ∧ c * D t ^ (-a / 2) ≤ (x t / 2) ^ (r t)) :
    ((-E 0 1 = 1 ∨ -E 0 1 = -1) ∧
    ∃ (fields : ℕ → IntermediateField K L)
      (fin : ∀ t, FiniteDimensional K (fields t))
      (normal : ∀ t, Normal K (fields t)),
    (∀ t, ground t ≤ fields t) ∧
    let M := fun t => ↥(fields t)
    letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
    letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
    letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
    ∃ (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
      (hQ : ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R)
      (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
      (basis : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)),
    (∀ d : CurveBetti W L, IsOpen (Set.range d.tate) →
    ∀ᶠ t in atTop, ∀ p : ↥(pool t), ∀ A : (Mat2 (ZMod p.val))ˣ,
    ∃ g : M t ≃ₐ[K] M t, ∀ X : PureCopies (ZMod (N t)),
      (pureRepresentation (N t) (β t) g X).1.map (ZMod.castHom (hd t p) (ZMod p.val)) =
        A.val * X.1.map (ZMod.castHom (hd t p) (ZMod p.val)) ∧
      (pureRepresentation (N t) (β t) g X).2.map (ZMod.castHom (hd t p) (ZMod p.val)) =
        A.val * X.2.map (ZMod.castHom (hd t p) (ZMod p.val))) ∧
  let σ := fun t => wordRepresentation (2*r₀)
      (columnProduct (columnLinear (N t) (restrictPoints G (fieldPointArrow K (M t)) R)
        (Q t) (hQ t) (fun g : M t ≃ₐ[K] M t => smul_extendPoints g R) (basis t))
        (pureRepresentation (N t) (β t)))
  let F := fun t => stageForms (symmetryForms (Col I (PairIndex I)) (2*r₀)) (pureCoordinates (2*r₀) w)
      (H t) (ε t) (j t)
  let W := fun t (p : ↥(pool t)) => reducedEquationLattice p.val (F t)
    ∀ (B : ∀ t, ∀ p : ↥(pool t), Submodule (ZMod p.val) (MarkWord I (PairIndex I) (2*r₀) → ZMod p.val))
      [∀ t, ∀ p : ↥(pool t), Fintype (B t p →ₗ[ZMod p.val] W t p)]
      (h : ∀ t, ∀ p : ↥(pool t), IsCompl (W t p) (B t p)),
      (∀ᶠ t in atTop, ∀ z : ∀ p : ↥(pool t), B t p →ₗ[ZMod p.val] W t p,
        Nonempty (NodeOrbitData base (pool t) (hq t) (hd t) (F t) (B t) (h t)
          (σ t) (r t) (y t) z (D t ^ (-a)))) →
      ∀ᶠ t in atTop, ∀ u₀ c₀, ∀ v ∈ markedStage r₀ w (H t) (ε t) (j t),
        tensorAction (2*r₀) (markMatrix (fun j : PairIndex I => j.val.1) (fun j => j.val.2) ((-E 0 1 : ℤ):ℂ) (n:ℂ) u₀ c₀) v ∈
          markedStage r₀ w (H t) (ε t) (j t)) := by
  let ha := torsionCountOfPeriods W exp Λ hexp hinj exactness
  let div := divisionOfPeriods W exp Λ hexp hinj exactness
  let tower := markedDivisionTower W P div
  let start := markedDivisionTower_start W P div
  let step := markedDivisionTower_step W P div
  have commBase : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) y,
      identify (g • y) = g • identify y := fun _ g y => hb g.val y
  obtain ⟨sign, fields, fin, normal, contains, rest⟩ :=
    cartier_stage W exp Λ hexp hinj exactness ha G B identify commBase R n nonzero
      E skew unit P tower start step i p hi hp exactnessExt comm proj ho div duality
      r₀ w H ε j l pool hH hpPool many ground hq hd base y hy r u b x D c a hc haPos hD
      bounds budget
  refine ⟨sign, fields, fin, normal, contains, ?_⟩
  intro M
  letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
  letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
  letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
  obtain ⟨Q, hQ, β, basis, stage⟩ := rest
  refine ⟨Q, hQ, β, basis, ?_, stage⟩
  intro d opened
  exact pure_full_pool d opened B M N identify hb β pool y hy
    (bounds.mono fun _ ht => ht.2.2) hd

end Q484.Height
