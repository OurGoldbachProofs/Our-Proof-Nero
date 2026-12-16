import Q484.Curve.StollSimpleFactors
import Q484.Curve.StollFixedFactors
import Q484.Curve.StollSelectorImage
import Q484.Curve.StollSelectorLie
import Q484.Curve.StollSelectorRange
import Q484.Curve.StollProductSelector
namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj
open CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] fieldPointModule endTensorModule
variable {F L : Type} [Field F] [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F L] {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

set_option maxHeartbeats 9000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem stollHighLie [CharZero F] [Algebra ℚ L] [IsAlgClosed F]
    {I : Type} [Fintype I] (d e : I → ℕ)
    (A₀ : AbelianVariety F) {g : ℕ} (C₀ : A₀.parameters (Fin g))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good₀ : A₀.goodParameters C₀)
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed L]
    [Countable F] (Bfac : I → AbelianVariety ℚ)
    (orth : ∀ i j, i ≠ j → ∀ g : (Bfac i).variety ⟶ (Bfac j).variety, ∀ [IsMonHom g], g = 1)
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (polar : ∀ (P B : AbelianVariety F) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety F) (φ : P.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (main : allPlacesAbelianLogarithm) (hdense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (Cfac : ∀ j, (modelBaseObject (Bfac j) F).parameters (Fin (d j))) (hgfac : ∀ j, (modelBaseObject (Bfac j) F).goodParameters (Cfac j))

    (B₀ : AbelianVariety ℚ) (iso₀ : A₀.variety ≅ ambientBase B₀.variety F)
    [IsMonHom iso₀.hom]
    [∀ i, Nontrivial (modelBaseObject (Bfac i) F).points]
    (simple : ∀ i, modelSimple (modelBaseObject (Bfac i) F) (Bfac i) (modelBaseIso (Bfac i) F))
    (fg : ∀ i, Module.Finite ℤ ↥(fieldEndRing (modelBaseObject (Bfac i) F) F))
    [∀ i, Module.Finite ℤ (Bfac i).points]
    (πk : ∀ i, Fin (e i) → (B₀.variety ⟶ (Bfac i).variety)) [∀ i b, IsMonHom (πk i b)]
    (log₀ : A₀.points →+ (Fin g → L)) (norm₀ : A₀.normalizedLog p C₀ log₀)
    (trans : (Fin g → L) ≃ₗ[L] E)
    (π : ∀ i, Fin (e i) → (A₀.variety ⟶ (modelBaseObject (Bfac i) F).variety)) [∀ i b, IsMonHom (π i b)]
    (ProdA : AbelianVariety F) (proj : ∀ j : Σ i, Fin (e i), ProdA.variety ⟶ (modelBaseObject (Bfac j.1) F).variety)
    [∀ j, IsMonHom (proj j)]
    (hprod : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (modelBaseObject (Bfac j.1) F).variety) ProdA.variety proj))
    (φ : A₀.variety ⟶ ProdA.variety) [IsMonHom φ] [IsFinite φ.left] [Surjective φ.left] [Etale φ.left]
    (fac : ∀ i b, φ ≫ proj ⟨i,b⟩ = π i b)
    (sq : ∀ i b, π i b ≫ (modelBaseIso (Bfac i) F).hom =
      iso₀.hom ≫ (Over.pullback (fieldSpecMap ℚ F)).map (πk i b))
    :
    ∃ Jbase : (Fin g → F) ≃ₗ[F] (∀ i, Fin (e i) → Fin (d i) → F),
      (∀ k i b l, Jbase (Pi.single k 1) i b l =
        (A₀.trivialExtension.coordinateMatrix C₀
          (A₀.trivial_goodParameters C₀ good₀) ((Cfac i).pull (π i b)
            (MonObj.one_comp (X := fieldSource F) (π i b)))) l k) ∧
      let V := stollFixed A₀ (modelInclusion A₀ B₀ iso₀).range log₀
      (∀ v, v ∈ V ↔ ∀ i, finrank ℤ (Bfac i).points < d i → Jbase v i = 0) ∧
      ((∀ i, finrank ℤ (Bfac i).points < d i) → V = ⊥) ∧
      ∃ (H : AbelianVariety F) (j : H.variety ⟶ A₀.variety) (_ : IsMonHom j),
        IsClosedImmersion j.left ∧ subgroupLie H A₀ j C₀ = V := by
  classical
  obtain ⟨J,hJ,mem⟩ := stollSimpleFactors d e A₀ C₀ p good₀ Bfac orth ff polar main hdense
    Cfac hgfac B₀ iso₀ simple fg πk log₀ norm₀ trans π ProdA proj hprod φ fac sq
  obtain ⟨fixed,low⟩ := stollFixedFactors A₀ (modelInclusion A₀ B₀ iso₀) log₀ trans d e
    (fun i => finrank ℤ (Bfac i).points) J mem
  refine ⟨J,hJ,fixed,low,?_⟩
  let S := fun i => d i ≤ finrank ℤ (Bfac i).points
  let A := fun i => modelBaseObject (Bfac i) F
  obtain ⟨r,mr,t,ht,hr⟩ := stollProductSelector e A₀ A π ProdA proj hprod φ fac S
  obtain ⟨H,j,mj,cl,_,eq⟩ := stollSelectorImage L p A₀ C₀ r
  refine ⟨H,j,mj,cl,eq.trans ?_⟩
  ext v
  rw [fixed v]
  have h := stollSelectorRange (lieParameterEquiv A₀ C₀ good₀) J
    (factorDifferential A₀ A₀ r) S t ht
    (stollSelectorLie d e A₀ C₀ good₀ A Cfac hgfac π J hJ r S t hr) v
  simp only [S,not_le] at h
  have he : (lieParameterEquiv A₀ C₀ good₀).toLinearMap = Q484.Spread.chartDerivative C₀ := by
    ext x i
    rfl
  rw [he] at h
  exact h

end Q484.Curve
