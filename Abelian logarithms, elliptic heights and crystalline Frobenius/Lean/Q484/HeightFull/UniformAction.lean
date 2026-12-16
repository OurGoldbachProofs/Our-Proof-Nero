import Q484.HeightFull.FiniteAction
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
private theorem uniform_levels {A : Type} (P : ℕ → A → Prop)
    (seq : ∀ a : ℕ → A, ∀ᶠ t : ℕ in atTop, P t (a t)) :
    ∃ t : ℕ, ∀ a, P t a := by
  by_contra! bad
  choose a ha using bad
  obtain ⟨t,ht⟩ := (seq a).exists
  exact ha t ht

private theorem eventual_open_implication {A : Type} (P : A → Prop) (Q : ℕ → Prop)
    (h : ∀ a, P a → ∀ᶠ t in atTop, Q t) :
    ∀ᶠ t in atTop, ∀ a, P a → Q t := by
  by_cases existsA : ∃ a, P a
  · obtain ⟨a,ha⟩ := existsA
    exact (h a ha).mono fun _ ht _ _ => ht
  · exact Eventually.of_forall fun _ a ha => (existsA ⟨a,ha⟩).elim

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem uniform_marked_action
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
    (ground : IntermediateField K L) [FiniteDimensional K ground] :
    (-E 0 1 = 1 ∨ -E 0 1 = -1) ∧
    ∃ cutoff : ℕ, ∀ level : {N : ℕ // N ≠ 0},
    let N := level.val
    letI : NeZero N := ⟨level.property⟩
    ∃ (field : IntermediateField K L)
      (fin : FiniteDimensional K field) (normal : Normal K field),
    ground ≤ field ∧
    Module.finrank K field ≤ Module.finrank K (IntermediateField.normalClosure K ground L) *
      N ^ labelExponent I ∧
    IsColumnComposite G B N R ground field ∧
    let M := ↥field
    letI : NumberField M := towerNumberField K M
    letI : IsGalois K M := towerGalois K M
    letI : Fintype (M ≃ₐ[K] M) := Fintype.ofFinite _
    ∃ (Q : schemePoints G (Over.mk (fieldSpecMap K M)))
      (hQ : N • Q = restrictPoints G (fieldPointArrow K M) R)
      (β : killedBy N (schemePoints B (Over.mk (fieldSpecMap K M))) ≃+ ZMod N × ZMod N)
      (basis : killedBy N (schemePoints G (Over.mk (fieldSpecMap K M))) ≃+ TorsionCoords I N),
    ∀ (l : Nat.Primes), cutoff ≤ l.val → ∀ (hd : l.val ∣ N),
      (∀ d : CurveBetti W L, IsOpen (Set.range d.tate) →
       ∀ A : (Mat2 (ZMod l.val))ˣ, ∃ g : M ≃ₐ[K] M, ∀ X : PureCopies (ZMod N),
        (pureRepresentation N β g X).1.map (ZMod.castHom hd (ZMod l.val)) =
          A.val * X.1.map (ZMod.castHom hd (ZMod l.val)) ∧
        (pureRepresentation N β g X).2.map (ZMod.castHom hd (ZMod l.val)) =
          A.val * X.2.map (ZMod.castHom hd (ZMod l.val))) ∧
      ∃ hn : (n : ZMod l.val) ≠ 0,
      ∀ (u : I → ZMod l.val × ZMod l.val) (c : PairIndex I → ZMod l.val),
      ∃ g : M ≃ₐ[K] M,
        (∀ z : killedBy l.val (schemePoints B (Over.mk (fieldSpecMap K M))), g • z.val = z.val) ∧
        ∀ m Y, originalLabels I (n : ZMod l.val) hn (reduceRepresentation hd
          (columnProduct (columnLinear N _ Q hQ
            (fun g : M ≃ₐ[K] M => smul_extendPoints g R) basis)
            (pureRepresentation N β)) g ((originalLabels I (n : ZMod l.val) hn).symm (m,Y))) =
          (mOneAct ((-E 0 1 : ℤ) : ZMod l.val) (n : ZMod l.val) u c m,Y) := by
  have diag : ∀ j, E j j = 0 := fun j => by have h := skew j j; omega
  refine ⟨betti_sign E diag skew unit,uniform_levels _ ?_⟩
  intro levels
  let N := fun t => (levels t).val
  letI : ∀ t, NeZero (N t) := fun t => ⟨(levels t).property⟩
  let pool := fun t => (N t).primeFactors.filter (fun p => t ≤ p)
  letI : ∀ t, ∀ l : ↥(pool t), Fact l.val.Prime := fun t l =>
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp l.property).1⟩
  have hd : ∀ t, ∀ l : ↥(pool t), l.val ∣ N t :=
    fun t l => Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp l.property).1
  obtain ⟨_,fields,fin,normal,contain,degree,shape,rest⟩ :=
    finite_marked_action W exp Λ hexp hinj exactness G B identify hb R n nonzero E skew unit
      P i p hi hp exactnessExt comm proj ho duality (fun _ => ground) N pool id tendsto_id
      (Eventually.of_forall fun _ _ h => (Finset.mem_filter.mp h).2) hd
  let M := fun t => ↥(fields t)
  letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
  letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
  letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
  obtain ⟨Q,hQ,β,basis,full,marked⟩ := rest
  have all := eventual_open_implication (fun d : CurveBetti W L => IsOpen (Set.range d.tate)) _ full
  filter_upwards [all,marked] with t ht hm
  intro levelN
  refine ⟨fields t,fin t,normal t,contain t,degree t,shape t,?_⟩
  intro M₀
  refine ⟨Q t,hQ t,β t,basis t,?_⟩
  intro l hl hd'
  have hmem : l.val ∈ pool t := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨l.property,hd',(levels t).property⟩,hl⟩
  exact ⟨fun d opened => ht d opened ⟨l.val,hmem⟩,hm ⟨l.val,hmem⟩⟩

end Q484.Height


