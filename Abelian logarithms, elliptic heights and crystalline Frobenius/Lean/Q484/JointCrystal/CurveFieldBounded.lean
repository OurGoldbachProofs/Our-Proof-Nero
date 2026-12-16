import Q484.JointCrystal.CurveFieldBudget
import Q484.JointCrystal.CurveFieldPool
import Q484.Division.Descent
import Q484.Height.CompositeBasis

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Division Q484.Height Q484.Geometry Q484.Readout Q484.Crystal Q484.Upper WeierstrassCurve.Affine

variable {K L I : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
  [IsAlgClosed L] [CharZero K] [CharZero L] [DecidableEq L] [Algebra L ℂ]
  [LinearOrder I] [Fintype I] [Fintype (Col I (PairIndex I))]
  (W W₀ : WeierstrassCurve.Affine K) (d₀ : CurveBetti W₀ L) (d₁ : CurveBetti W L)
  (G B B₀ : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
  [GrpObj B₀] [IsCommMonObj B₀] [LocallyOfFiniteType B₀.hom]
  [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]

local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))
local notation "El" => Point (W.baseChange L)

private theorem pure_field_degree (N : ℕ) [NeZero N]
    (b : fieldRows B L ≃+ El) (d : CurveBetti W L) :
    let H := divStabilizer K L N (0 : fieldRows B L)
    let E := IntermediateField.fixedField H
    FiniteDimensional K E ∧ Normal K E ∧ E.fixingSubgroup = H ∧ Module.finrank K E ≤ N ^ 7 := by
  let e := d.basis N (NeZero.ne N)
  let label : (Fin 2 → ZMod N) →+ fieldRows B L :=
    { toFun := fun v => b.symm (e.symm (v 0,v 1)).val
      map_zero' := by
        change b.symm (e.symm 0).val = 0
        rw [map_zero]
        exact map_zero b.symm
      map_add' := by
        intro v w
        change b.symm (e.symm ((v 0,v 1) + (w 0,w 1))).val = _
        rw [map_add]
        exact map_add b.symm _ _ }
  have onto (x : fieldRows B L) (hx : N • x = 0) : ∃ v, label v = x := by
    let z : killedBy N El := ⟨b x, by change N • b x = 0; rw [← map_nsmul,hx,map_zero]⟩
    refine ⟨![(e z).1,(e z).2],?_⟩
    change b.symm (e.symm (e z)).val = x
    rw [e.symm_apply_apply]
    exact b.symm_apply_apply x
  have tors (v) : N • label v = 0 := by
    change N • b.symm (e.symm (v 0,v 1)).val = 0
    rw [← map_nsmul,show N • (e.symm (v 0,v 1)).val = 0 from (e.symm _).property,map_zero]
  have h := level_finite_normal (K := K) (Ω := L) (N := N) (E := B) (0 : fieldRows B L)
    (fun σ => by rw [smul_zero,smul_zero]) label onto tors
  simpa only [Fintype.card_fin, show 2 ^ 2 + 2 + 1 = (7 : ℕ) by decide] using h

private theorem mixed_field_degree (N : ℕ) [NeZero N] (q : ExtPts)
    (fixed : ∀ σ : L ≃ₐ[K] L, σ • (N • q) = N • q)
    (b : killedBy N ExtPts ≃+ TorsionCoords I N) :
    let H := divStabilizer K L N q
    let E := IntermediateField.fixedField H
    FiniteDimensional K E ∧ Normal K E ∧ E.fixingSubgroup = H ∧
      Module.finrank K E ≤ N ^ (Fintype.card (Col I (PairIndex I)) ^ 2 +
        Fintype.card (Col I (PairIndex I)) + 1) := by
  let label : (Col I (PairIndex I) → ZMod N) →+ ExtPts :=
    { toFun := fun v => (b.symm (columnSplit I N v).1.2).val
      map_zero' := by rw [map_zero]; exact congrArg Subtype.val (map_zero b.symm)
      map_add' := by
        intro v w
        rw [map_add]
        exact congrArg Subtype.val (map_add b.symm _ _) }
  apply level_finite_normal (E := G) q fixed label
  · intro x hx
    let z : killedBy N ExtPts := ⟨x,hx⟩
    refine ⟨(columnSplit I N).symm ((0,b z),0),?_⟩
    change (b.symm (columnSplit I N ((columnSplit I N).symm ((0,b z),0))).1.2).val = x
    rw [LinearEquiv.apply_symm_apply]
    exact congrArg Subtype.val (b.symm_apply_apply z)
  · exact fun v => (b.symm (columnSplit I N v).1.2).property



include d₀ d₁ in
set_option maxHeartbeats 1800000 in
theorem curve_field_bounded (N : ℕ) [NeZero N]
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (i : (PairIndex I → Additive Lˣ) →+ ExtPts) (π : ExtPts →+ (I → El))
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : ∀ y, π y = 0 ↔ ∃ z, i z = y)
    (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : El => m • a))
    (b₀ : fieldRows B₀ L ≃+ Point (W₀.baseChange L))
    (b₁ : fieldRows B L ≃+ El) :
    ∃ M : IntermediateField K L, FiniteDimensional K M ∧ Normal K M ∧
      Module.finrank K M ≤ N ^ (Fintype.card (Col I (PairIndex I)) ^ 2 +
        Fintype.card (Col I (PairIndex I)) + 1 + 7 + 7) ∧
      ∃ Q : fieldRows G M, N • Q = restrictPoints G (fieldPointArrow K M) R ∧
        Function.Surjective (torsionProjection N (towerPoints K M L G)) ∧
        Function.Surjective (torsionProjection N (towerPoints K M L B₀)) ∧
        Function.Surjective (torsionProjection N (towerPoints K M L B)) ∧
        M.fixingSubgroup = divStabilizer K L N (towerPoints K M L G Q) ⊓
          divStabilizer K L N (0 : fieldRows B₀ L) ⊓ divStabilizer K L N (0 : fieldRows B L) := by
  letI : Finite (killedBy N El) := Finite.of_injective _ (d₁.basis N (NeZero.ne _)).injective
  obtain ⟨⟨q,hq⟩,_⟩ := column_division N i π hi hπ hex (div N (NeZero.pos _))
    (restrictPoints G (fieldPointArrow K L) R)
  have fixed (σ : L ≃ₐ[K] L) : σ • (N • q) = N • q := by rw [hq]; exact smul_extendPoints σ R
  obtain ⟨b,_⟩ := composite_mixed_torsion_basis N i π hi hπ hex
    (splitTorus_divisible N (NeZero.pos N))
    (coordinateKilledBy N (PairIndex I) (canonicalBettiRoot L N (NeZero.ne N)))
    (coordinateKilledBy N I (d₁.basis N (NeZero.ne N)))
  let H := divStabilizer K L N q
  let J := divStabilizer K L N (0 : fieldRows B₀ L)
  let T := divStabilizer K L N (0 : fieldRows B L)
  letI : H.Normal := divStabilizer_normal fixed
  letI : J.Normal := divStabilizer_normal (N := N) (Q := (0 : fieldRows B₀ L))
    (fun σ : L ≃ₐ[K] L => by rw [smul_zero,smul_zero])
  letI : T.Normal := divStabilizer_normal (N := N) (Q := (0 : fieldRows B L))
    (fun σ : L ≃ₐ[K] L => by rw [smul_zero,smul_zero])
  have h := curve_kernel_budget (H ⊓ J) T
    (curve_kernel_budget H J (mixed_field_degree G N q fixed b) (pure_field_degree W₀ B₀ N b₀ d₀))
    (pure_field_degree W B N b₁ d₁)
  let M := IntermediateField.fixedField (H ⊓ J ⊓ T)
  obtain ⟨Q,hQ⟩ := descendFixed G (H ⊓ J ⊓ T) q fun σ hσ => (mem_divStabilizer.mp hσ.1.1).2.1
  refine ⟨M,h.1,h.2.1,h.2.2.2,Q,split_division_eq K M L G N R Q q hq hQ,
    split_torsion_onto K M L G N ?_,split_torsion_onto K M L B₀ N ?_,
    split_torsion_onto K M L B N ?_,?_⟩
  · exact fun z => descendFixed G (H ⊓ J ⊓ T) z.val fun σ hσ =>
      (mem_divStabilizer.mp hσ.1.1).1 z.val z.property
  · exact fun z => descendFixed B₀ (H ⊓ J ⊓ T) z.val fun σ hσ =>
      (mem_divStabilizer.mp hσ.1.2).1 z.val z.property
  · exact fun z => descendFixed B (H ⊓ J ⊓ T) z.val fun σ hσ =>
      (mem_divStabilizer.mp hσ.2).1 z.val z.property
  · rw [hQ]
    exact h.2.2.1


include d₀ d₁ in
set_option maxHeartbeats 1800000 in
theorem curve_field_pool_bounded (N : ℕ → ℕ) [∀ t, NeZero (N t)]
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (i : (PairIndex I → Additive Lˣ) →+ ExtPts) (π : ExtPts →+ (I → El))
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : ∀ y, π y = 0 ↔ ∃ z, i z = y)
    (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : El => m • a))
    (b₀ : fieldRows B₀ L ≃+ Point (W₀.baseChange L))
    (b₁ : fieldRows B L ≃+ El) :
    ∃ M : ℕ → IntermediateField K L, (∀ t, FiniteDimensional K (M t)) ∧
      (∀ t, Normal K (M t)) ∧
      (∀ t, Module.finrank K (M t) ≤ N t ^ (Fintype.card (Col I (PairIndex I)) ^ 2 +
        Fintype.card (Col I (PairIndex I)) + 1 + 7 + 7)) ∧
      ∃ Q : ∀ t, fieldRows G (M t),
        (∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R) ∧
        (∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L G))) ∧
        (∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L B₀))) ∧
        (∀ t, Function.Surjective (torsionProjection (N t) (towerPoints K (M t) L B))) ∧
        (∀ t, (M t).fixingSubgroup = divStabilizer K L (N t) (towerPoints K (M t) L G (Q t)) ⊓
          divStabilizer K L (N t) (0 : fieldRows B₀ L) ⊓ divStabilizer K L (N t) (0 : fieldRows B L)) := by
  choose M hM using fun t => curve_field_bounded W W₀ d₀ d₁ G B B₀ (N t) R i π hi hπ hex div b₀ b₁
  choose Q hQ using fun t => (hM t).2.2.2
  exact ⟨M,fun t => (hM t).1,fun t => (hM t).2.1,fun t => (hM t).2.2.1,Q,
    fun t => (hQ t).1,fun t => (hQ t).2.1,fun t => (hQ t).2.2.1,
    fun t => (hQ t).2.2.2.1,fun t => (hQ t).2.2.2.2⟩

end Q484.JointCrystal
