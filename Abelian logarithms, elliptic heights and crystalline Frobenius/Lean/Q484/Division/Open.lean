import Q484.Spread.Points
import Q484.Readout.SchemeGrid

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout
open scoped CategoryTheory.MonObj

namespace Q484.Division
universe u

/-- A common finite field of definition for the division labels and a root
of unity gives a subgroup fixing all the data in §2. -/
theorem exists_finite_fixing_points {K Ω : Type u} [Field K] [Field Ω]
    [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (E : Over (Spec (.of K))) [GrpObj E] [LocallyOfFiniteType E.hom]
    {Idx : Type*} [Finite Idx] (b : Idx → fieldRows E Ω) (ζ : Ω) :
    ∃ D : IntermediateField K Ω, FiniteDimensional K D ∧
      ∀ σ ∈ D.fixingSubgroup, (∀ i, σ • b i = b i) ∧ σ ζ = ζ := by
  classical
  let F := IntermediateField.adjoin K (↑({ζ} : Finset Ω) : Set Ω)
  letI : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin
    fun z _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) z).isIntegral
  obtain ⟨D, hD, hFD, y, hy⟩ := Q484.Spread.exists_finite_points E.hom
    (fun i => (b i).toMul.left) (fun i => Over.w (b i).toMul) F
  refine ⟨D, hD, fun σ hσ => ?_⟩
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  refine ⟨fun i => ?_, hσ ζ (hFD (IntermediateField.subset_adjoin K _ (by simp)))⟩
  have h : galoisArrow σ ≫ towerArrow K D Ω = towerArrow K D Ω := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap D Ω)) =
      Spec.map (CommRingCat.ofHom (algebraMap D Ω))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact hσ x x.property
  let yi : Over.mk (fieldSpecMap K D) ⟶ E := Over.homMk (y i) (hy i).1
  have hb : towerArrow K D Ω ≫ yi = (b i).toMul := by
    apply Over.OverMorphism.ext
    exact (hy i).2
  change Additive.ofMul (galoisArrow σ ≫ (b i).toMul) = Additive.ofMul (b i).toMul
  rw [← hb, ← Category.assoc, h]

end Q484.Division
