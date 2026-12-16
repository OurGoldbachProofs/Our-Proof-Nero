import Q484.Division.Open

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout
open scoped CategoryTheory.MonObj

open IntermediateField
namespace Q484.Height
universe u

theorem exists_finite_split {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]
    (E : Over (Spec (.of K))) [GrpObj E] [LocallyOfFiniteType E.hom]
    {Idx : Type*} [Finite Idx] (b : Idx → fieldRows E Ω)
    (D : IntermediateField K Ω) [FiniteDimensional K D] :
    ∃ F : IntermediateField K Ω, FiniteDimensional K F ∧ Normal K F ∧ D ≤ F ∧
      ∀ i, ∃ y, towerPoints K F Ω E y = b i := by
  obtain ⟨L, hL, hDL, x, hx⟩ := Q484.Spread.exists_finite_points E.hom
    (fun i => (b i).toMul.left) (fun i => Over.w (b i).toMul) D
  let F := normalClosure K L Ω
  have hLF : L ≤ F := le_normalClosure L
  let j := CommRingCat.ofHom (IntermediateField.inclusion hLF).toRingHom
  have : Normal K Ω := normal_iff.mpr fun z =>
    ⟨(Algebra.IsAlgebraic.isAlgebraic (R := K) z).isIntegral, IsAlgClosed.splits _⟩
  refine ⟨F, inferInstance, inferInstance, hDL.trans hLF, fun i => ?_⟩
  have h : (Spec.map j ≫ x i) ≫ E.hom = fieldSpecMap K F := by
    rw [Category.assoc, (hx i).1]
    unfold fieldSpecMap
    rw [← Spec.map_comp]
    rfl
  refine ⟨Additive.ofMul (Over.homMk (Spec.map j ≫ x i) h), ?_⟩
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change fieldSpecMap F Ω ≫ Spec.map j ≫ x i = (b i).toMul.left
  rw [← Category.assoc]
  unfold fieldSpecMap
  rw [← Spec.map_comp]
  exact (hx i).2

theorem exists_finite_split_pair {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω]
    (E B : Over (Spec (.of K))) [GrpObj E] [LocallyOfFiniteType E.hom]
    [GrpObj B] [LocallyOfFiniteType B.hom]
    {Idx J : Type*} [Finite Idx] [Finite J] (b : Idx → fieldRows E Ω) (c : J → fieldRows B Ω)
    (D : IntermediateField K Ω) [FiniteDimensional K D] :
    ∃ F : IntermediateField K Ω, FiniteDimensional K F ∧ Normal K F ∧ D ≤ F ∧
      (∀ i, ∃ y, towerPoints K F Ω E y = b i) ∧ ∀ k, ∃ y, towerPoints K F Ω B y = c k := by
  obtain ⟨L, hL, hDL, x, hx⟩ := Q484.Spread.exists_finite_points E.hom
    (fun i => (b i).toMul.left) (fun i => Over.w (b i).toMul) D
  obtain ⟨F, hF, hn, hLF, hc⟩ := exists_finite_split B c L
  let j := CommRingCat.ofHom (IntermediateField.inclusion hLF).toRingHom
  refine ⟨F, hF, hn, hDL.trans hLF, fun i => ?_, hc⟩
  have h : (Spec.map j ≫ x i) ≫ E.hom = fieldSpecMap K F := by
    rw [Category.assoc, (hx i).1]
    unfold fieldSpecMap
    rw [← Spec.map_comp]
    rfl
  refine ⟨Additive.ofMul (Over.homMk (Spec.map j ≫ x i) h), ?_⟩
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change fieldSpecMap F Ω ≫ Spec.map j ≫ x i = (b i).toMul.left
  rw [← Category.assoc]
  unfold fieldSpecMap
  rw [← Spec.map_comp]
  exact (hx i).2

end Q484.Height

