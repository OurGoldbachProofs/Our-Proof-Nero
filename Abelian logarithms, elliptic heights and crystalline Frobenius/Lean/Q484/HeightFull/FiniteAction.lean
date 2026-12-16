import Q484.HeightFull.BoundedField
import Q484.HeightFull.OriginalLabel
import Q484.HeightFull.LabelPool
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
theorem finite_marked_action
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
    [Algebra.IsAlgebraic K L]
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]
    (ground : ℕ → IntermediateField K L) [∀ t, FiniteDimensional K (ground t)]
    (N : ℕ → ℕ) [∀ t, NeZero (N t)]
    (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (y : ℕ → ℕ) (hy : Tendsto y atTop atTop)
    (lower : ∀ᶠ t in atTop, ∀ p ∈ pool t, y t ≤ p)
    (hd : ∀ t, ∀ p : ↥(pool t), p.val ∣ N t) :
    ((-E 0 1 = 1 ∨ -E 0 1 = -1) ∧
    ∃ (fields : ℕ → IntermediateField K L)
      (fin : ∀ t, FiniteDimensional K (fields t))
      (normal : ∀ t, Normal K (fields t)),
    (∀ t, ground t ≤ fields t) ∧
    (∀ t, Module.finrank K (fields t) ≤ Module.finrank K (IntermediateField.normalClosure K (ground t) L) *
      (N t) ^ labelExponent I) ∧
    (∀ t, IsColumnComposite G B (N t) R (ground t) (fields t)) ∧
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
    ∀ᶠ t in atTop, ∀ p : ↥(pool t), ∃ hn : (n : ZMod p.val) ≠ 0,
      ∀ (u : I → ZMod p.val × ZMod p.val) (c : PairIndex I → ZMod p.val),
      ∃ g : M t ≃ₐ[K] M t,
        (∀ z : killedBy p.val (schemePoints B (Over.mk (fieldSpecMap K (M t)))), g • z.val = z.val) ∧
        ∀ m Y, originalLabels I (n : ZMod p.val) hn (reduceRepresentation (hd t p)
          (columnProduct (columnLinear (N t) _ (Q t) (hQ t)
            (fun g : M t ≃ₐ[K] M t => smul_extendPoints g R) (basis t))
            (pureRepresentation (N t) (β t))) g ((originalLabels I (n : ZMod p.val) hn).symm (m,Y))) =
          (mOneAct ((-E 0 1 : ℤ) : ZMod p.val) (n : ZMod p.val) u c m,Y)) := by
  let ha := torsionCountOfPeriods W exp Λ hexp hinj exactness
  let div := divisionOfPeriods W exp Λ hexp hinj exactness
  let tower := markedDivisionTower W P div
  let start := markedDivisionTower_start W P div
  let step := markedDivisionTower_step W P div
  have commBase : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) y,
      identify (g • y) = g • identify y := fun _ g y => hb g.val y
  have diag : ∀ j, E j j = 0 := fun j => by have h := skew j j; omega
  choose fields hf using fun t => bounded_column_field G B (N t) R i p hi hp exactnessExt
    (div _ (NeZero.pos _)) identify (BaseCoord _ (NeZero.ne (N t)) (ha _ (NeZero.ne (N t)))) (ground t)
  letI fin := fun t => (hf t).1
  letI normal := fun t => (hf t).2.1
  choose Q hpoint using fun t => (hf t).2.2.2.2.2
  refine ⟨betti_sign E diag skew unit, fields, fin, normal, fun t => (hf t).2.2.1, fun t => (hf t).2.2.2.1, fun t => (hf t).2.2.2.2.1, ?_⟩
  intro M
  letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
  letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
  letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
  suffices goal : ∃ (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
      (b : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t)),
      ∀ᶠ t in atTop, ∀ p : ↥(pool t), (n : ZMod p.val) ≠ 0 ∧
      ∀ (u : I → ZMod p.val × ZMod p.val) (c : PairIndex I → ZMod p.val),
      ∃ g : M t ≃ₐ[K] M t,
        (∀ z : killedBy p.val (schemePoints B (Over.mk (fieldSpecMap K (M t)))), g • z.val = z.val) ∧
        ∀ m Y, columnSplit I p.val (reduceRepresentation (hd t p)
          (columnProduct (columnLinear (N t) _ (Q t) (hpoint t).1
            (fun g : M t ≃ₐ[K] M t => smul_extendPoints g R) (b t))
            (pureRepresentation (N t) (β t))) g ((columnSplit I p.val).symm (m,Y))) =
          (mOneAct ((-E 0 1 : ℤ) : ZMod p.val) 1 u c m,Y) by
    obtain ⟨β,b,good⟩ := goal
    refine ⟨Q,fun t => (hpoint t).1,β,b,?_,?_⟩
    · intro d opened
      exact pure_full_pool d opened B M N identify hb β pool y hy lower hd
    filter_upwards [good] with t ht
    intro l
    obtain ⟨hn,act⟩ := ht l
    refine ⟨hn,?_⟩
    intro u c
    obtain ⟨g,fix,hg⟩ := act u (fun a => c a / (n : ZMod l.val))
    exact ⟨g,fix,original_labels_action _ _ hn u c _ hg⟩
  refine galois_label_pool W exp Λ hexp hinj exactness ha G B n (-E 0 1) nonzero R M N Q
    (fun t => (hpoint t).1) (fun t => (hpoint t).2.1) (fun t => (hpoint t).2.2)
    i p hi hp exactnessExt div identify commBase pool y hy lower hd ?_
  filter_upwards [weierstrass_cartier_image W G P tower start step ho, duality,
    cofinite_cast n nonzero, cofinite_cast 2 (by decide)] with l hl hd' hn ht
  obtain ⟨e,alt,comparison,weil,pair,add,restrict,toric,equiv⟩ := hd'
  have ht2 : (2 : ZMod l.val) ≠ 0 := by simpa using ht
  let period := algebraicPeriod W L exp Λ hexp hinj exactness l.val l.property.ne_zero (ha _ l.property.ne_zero)
  let surj := algebraicPeriod_surjective W L exp Λ hexp hinj exactness l.val l.property.ne_zero (ha _ l.property.ne_zero)
  let ker := algebraicPeriod_ker W L exp Λ hexp hinj exactness l.val l.property.ne_zero (ha _ l.property.ne_zero)
  let ζ := canonicalRoot L l.val l.property.ne_zero
  have hz := canonicalRoot_spec L l.val l.property.ne_zero
  have hζ := canonicalRoot_primitive L l.val l.property.ne_zero
  have compare : (e (period (1,0)) (period (0,1))).val.toMul = ζ ^ (-E 0 1) :=
    complexRoot_descend_exp l.val ζ hz _ _ (comparison _ _
      (periodTower_fst W L exp Λ hexp hinj exactness ha l).symm
      (periodTower_snd W L exp Λ hexp hinj exactness ha l).symm)
  obtain ⟨perfect,orientation⟩ := betti_compare E skew unit l.val period surj ker ζ hζ e alt compare
  have result := hl i p hi hp exactnessExt (comm l) (bettiBasis l.val period surj ker)
    R proj (bettiRoot l.val ζ hζ) n hn ht2 e alt perfect weil pair add restrict toric equiv
    (div _ l.property.pos)
  rw [orientation] at result
  obtain ⟨q,d,hs,fixed,_,_,ab,tor,full⟩ := result
  exact ⟨q,d,hs,fixed,ab,tor,full⟩

end Q484.Height


