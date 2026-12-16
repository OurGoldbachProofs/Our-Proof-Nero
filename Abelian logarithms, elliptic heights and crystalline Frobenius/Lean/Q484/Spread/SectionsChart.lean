import Q484.Spread.SectionsTower

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
namespace Q484.Spread.Tower
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
    {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))} {ρ : Type} [Fintype ρ]

noncomputable abbrev stageScheme (X : Over (Spec (.of F))) (E : IntermediateField F K) :=
  Over.mk (pullback.fst (fieldSpecMap F E) X.hom)

noncomputable def stagePoint (x : fieldSource F ⟶ X) (E : IntermediateField F K) :
    fieldSource E ⟶ stageScheme X E :=
  Over.homMk (pullback.lift (𝟙 _) (fieldSpecMap F E ≫ x.left)
    (by rw [Category.id_comp, Category.assoc, Over.w]; exact (Category.comp_id _).symm))
    (pullback.lift_fst _ _ _)

theorem finiteChart (e : Y.left ≅ pullback (fieldSpecMap F K) X.hom)
    (he : e.hom ≫ pullback.fst _ _ = Y.hom)
    (x : fieldSource F ⟶ X) (y : fieldSource K ⟶ Y)
    (hxy : y.left ≫ e.hom ≫ pullback.snd _ _ = fieldSpecMap F K ≫ x.left)
    (C : RegularChart Y y ρ) :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∃ (B : RegularChart (stageScheme X E) (stagePoint x E) ρ)
        (h₀ : y.left ≫ (e.hom ≫ projection F K X.hom E) =
          fieldSpecMap E K ≫ (stagePoint x E).left),
        IsAffineOpen B.U ∧ ∃ h : (pullChart B _ h₀).U ≤ C.U,
          ∀ a, (pullChart B _ h₀).coord a = Y.left.presheaf.map (homOfLE h).op (C.coord a) := by
  obtain ⟨E, hE, V, hV, hz, h, t, ht⟩ :=
    finiteSections X.hom e (pointSupport Y y) C.U C.he C.coord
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
    exact hz
  exact ⟨E, hE, ⟨V, hmem, t⟩, h₀, hV, h, ht⟩

end Q484.Spread.Tower

