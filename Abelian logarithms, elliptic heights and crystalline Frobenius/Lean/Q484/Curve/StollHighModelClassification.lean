import Q484.Curve.StollHighClassification
import Q484.Curve.ModelProductBase
import Q484.Curve.ModelEtaleBase
import Q484.Curve.TraceCharts
import Q484.Curve.PositivePoints

namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
open Q484.Local CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
variable {F L : Type} [Field F] [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F L]

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 9000000 in
theorem stollHighModelClassification [CharZero F] [Algebra ℚ L] [IsAlgClosed F]
    {I : Type} [Fintype I] (e : I → ℕ) [Countable F] [Algebra.IsAlgebraic ℚ F]
    (B₀ : AbelianVariety ℚ) (Bfac : I → AbelianVariety ℚ) {g : ℕ}
    (C₀ : (modelBaseObject B₀ F).parameters (Fin g))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good₀ : (modelBaseObject B₀ F).goodParameters C₀)
    [IsAlgClosed L]
    (orth : ∀ i j, i ≠ j → ∀ g : (Bfac i).variety ⟶ (Bfac j).variety, ∀ [IsMonHom g], g = 1)
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (polar : ∀ (P B : AbelianVariety F) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety F) (φ : P.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (main : allPlacesAbelianLogarithm) (hdense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (positive : ∀ i, 0 < Module.finrank F (lieSpace (modelBaseObject (Bfac i) F).variety (modelBaseObject (Bfac i) F).origin))
    (simple : ∀ i, modelSimple (modelBaseObject (Bfac i) F) (Bfac i) (modelBaseIso (Bfac i) F))
    (fg : ∀ i, Module.Finite ℤ ↥(fieldEndRing (modelBaseObject (Bfac i) F) F))
    [∀ i, Module.Finite ℤ (Bfac i).points]
    (log₀ : (modelBaseObject B₀ F).points →+ (Fin g → L)) (norm₀ : (modelBaseObject B₀ F).normalizedLog p C₀ log₀)

    (P : AbelianVariety ℚ) (ρ : ∀ j : Σ i, Fin (e i), P.variety ⟶ (Bfac j.1).variety)
    [∀ j, IsMonHom (ρ j)]
    (h : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (Bfac j.1).variety) P.variety ρ))
    (φ : B₀.variety ⟶ P.variety) [IsMonHom φ] [IsFinite φ.left] [Surjective φ.left] [Etale φ.left]
    :
    let A₀ := modelBaseObject B₀ F
    let iso₀ := modelBaseIso B₀ F
    let d := fun i => finrank F (lieSpace (modelBaseObject (Bfac i) F).variety (modelBaseObject (Bfac i) F).origin)
    let π := fun i (b : Fin (e i)) => (Over.pullback (fieldSpecMap ℚ F)).map (φ ≫ ρ ⟨i,b⟩)
    letI : ∀ i b, IsMonHom (π i b) := fun i b => by unfold π; infer_instance
    ∃ Cfac : ∀ i, (modelBaseObject (Bfac i) F).parameters (Fin (d i)),
      (∀ i, (modelBaseObject (Bfac i) F).goodParameters (Cfac i)) ∧
    ∃ Jbase : (Fin g → F) ≃ₗ[F] (∀ i, Fin (e i) → Fin (d i) → F),
      (∀ k i b l, Jbase (Pi.single k 1) i b l =
        (A₀.trivialExtension.coordinateMatrix C₀
          (A₀.trivial_goodParameters C₀ good₀) ((Cfac i).pull (π i b)
            (MonObj.one_comp (X := fieldSource F) (π i b)))) l k) ∧
      let V := stollFixed A₀ (modelInclusion A₀ B₀ iso₀).range log₀
      (∀ v, v ∈ V ↔ ∀ i, finrank ℤ (Bfac i).points < d i → Jbase v i = 0) ∧
      ((∀ i, finrank ℤ (Bfac i).points < d i) → V = ⊥) ∧
      ∃ (H : AbelianVariety F) (j : H.variety ⟶ A₀.variety) (_ : IsMonHom j),
        IsClosedImmersion j.left ∧ subgroupLie H A₀ j C₀ = V ∧
        (∀ (X : AbelianVariety F) (u : X.variety ⟶ A₀.variety) [IsMonHom u],
          subgroupLie X A₀ u C₀ ≤ V → subgroupPoints X A₀ u ≤ subgroupPoints H A₀ j) ∧
        ∀ y : (modelBaseObject P F).points,
          (∀ i b, finrank ℤ (Bfac i).points < d i →
            mapPoints (modelBaseObject P F) (modelBaseObject (Bfac i) F) ((Over.pullback (fieldSpecMap ℚ F)).map (ρ ⟨i,b⟩)) y = 0) ↔
          ∃ x ∈ subgroupPoints H A₀ j, mapPoints A₀ (modelBaseObject P F) ((Over.pullback (fieldSpecMap ℚ F)).map φ) x = y := by
  classical
  let A := fun i => modelBaseObject (Bfac i) F
  let d := fun i => finrank F (lieSpace (A i).variety (A i).origin)
  choose Cfac hgfac using fun i => traceChartOfDim (A i) (d := d i) rfl
  letI : ∀ i, Nontrivial (A i).points := fun i => positive_points (A i) (positive i)
  let πk := fun i (b : Fin (e i)) => φ ≫ ρ ⟨i,b⟩
  let π := fun i (b : Fin (e i)) => (Over.pullback (fieldSpecMap ℚ F)).map (πk i b)
  letI hm : ∀ i b, IsMonHom (πk i b) := fun i b => by unfold πk; infer_instance
  letI hπ : ∀ i b, IsMonHom (π i b) := fun i b => by unfold π; infer_instance
  letI hr : ∀ j, IsMonHom ((Over.pullback (fieldSpecMap ℚ F)).map (ρ j)) := fun j => by infer_instance
  obtain ⟨hf,hi,hs,he⟩ := model_etale_base F B₀ P φ
  refine ⟨Cfac,hgfac,?_⟩
  refine stollHighClassification d e (modelBaseObject B₀ F) C₀ p good₀ Bfac orth ff polar main hdense
    Cfac hgfac B₀ (modelBaseIso B₀ F) simple fg πk log₀ norm₀ (LinearEquiv.refl L _) π
    (modelBaseObject P F) (fun j => (Over.pullback (fieldSpecMap ℚ F)).map (ρ j))
    (modelProductBase F (fun j : Σ i, Fin (e i) => Bfac j.1) P ρ h)
    ((Over.pullback (fieldSpecMap ℚ F)).map φ) ?_ ?_
  · intro i b
    exact ((Over.pullback (fieldSpecMap ℚ F)).map_comp φ (ρ ⟨i,b⟩)).symm
  · intro i b
    exact (Category.comp_id _).trans (Category.id_comp _).symm

end Q484.Curve




