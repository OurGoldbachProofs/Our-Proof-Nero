import Q484.Spread.SectionsWhole
import Q484.Spread.SectionsChart
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
namespace Q484.Spread.Tower
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
    {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))} {ρ : Type} [Fintype ρ]

private theorem recoverChart {y : fieldSource K ⟶ Y} {Z : Over (Spec (.of F))} {x : fieldSource F ⟶ Z}
    (C : RegularChart Y y ρ) (B : RegularChart Z x ρ) (π : Y.left ⟶ Z.left)
    (h₀ : y.left ≫ π = fieldSpecMap F K ≫ x.left)
    (h : π ⁻¹ᵁ B.U = C.U)
    (ht : ∀ a, π.appLE B.U C.U h.ge (B.coord a) = C.coord a) :
    pullChart B π h₀ = C := by
  cases C with
  | mk U hu s =>
    change π ⁻¹ᵁ B.U = U at h
    subst U
    have hs : (fun a => π.app B.U (B.coord a)) = s := by
      funext a
      exact (ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app π (U := B.U))
        (B.coord a)).symm.trans (ht a)
    subst s
    rfl
theorem exactChart [QuasiSeparatedSpace X.left] [TopologicalSpace.NoetherianSpace Y.left] (e : Y.left ≅ pullback (fieldSpecMap F K) X.hom)
    (he : e.hom ≫ pullback.fst _ _ = Y.hom)
    (x : fieldSource F ⟶ X) (y : fieldSource K ⟶ Y)
    (hxy : y.left ≫ e.hom ≫ pullback.snd _ _ = fieldSpecMap F K ≫ x.left)
    (C : RegularChart Y y ρ) :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∃ (B : RegularChart (stageScheme X E) (stagePoint x E) ρ)
        (h₀ : y.left ≫ (e.hom ≫ projection F K X.hom E) =
          fieldSpecMap E K ≫ (stagePoint x E).left),
        pullChart B _ h₀ = C := by
  obtain ⟨E, hE, V, h, t, ht⟩ := exactSections X.hom e C.U
    (TopologicalSpace.NoetherianSpace.isCompact _) C.coord
  let π := e.hom ≫ projection F K X.hom E
  have h₀ : y.left ≫ π = fieldSpecMap E K ≫ (stagePoint x E).left := by
    apply pullback.hom_ext
    · simp only [π, projection, baseProjection, stagePoint, Over.homMk_left,
        Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      change y.left ≫ e.hom ≫ pullback.fst _ _ ≫ fieldSpecMap E K = fieldSpecMap E K ≫ 𝟙 _
      rw [← Category.assoc e.hom, he, Over.w_assoc, Category.comp_id]
      exact Category.id_comp _
    · simp only [π, projection, baseProjection, stagePoint, Over.homMk_left,
        Category.assoc, pullback.lift_snd, hxy]
      rw [← Category.assoc]
      unfold fieldSpecMap
      rw [← Spec.map_comp]
      rfl
  have hmem : pointSupport (stageScheme X E) (stagePoint x E) ∈ V := by
    rw [← support_pull π (stagePoint x E) y h₀]
    change pointSupport Y y ∈ (e.hom ≫ projection F K X.hom E) ⁻¹ᵁ V
    rw [h]
    exact C.he
  let B : RegularChart (stageScheme X E) (stagePoint x E) ρ := ⟨V, hmem, t⟩
  exact ⟨E, hE, B, h₀, recoverChart C B π h₀ h ht⟩

end Q484.Spread.Tower
