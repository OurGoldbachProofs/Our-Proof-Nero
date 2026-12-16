import Q484.Spread.MorphismFamily

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry

namespace Q484.Spread.Tower
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

variable (F K : Type) [Field F] [Field K] [Algebra F K]

def changeComparison (E : IntermediateField F K) (X : Over (Spec (.of F))) :
    extendObject F K E X ≅ (Over.pullback (fieldSpecMap F E)).obj X where
  hom := Over.homMk (pullbackSymmetry (fieldSpecMap F E) X.hom).hom
    (pullbackSymmetry_hom_comp_snd _ _)
  inv := Over.homMk (pullbackSymmetry (fieldSpecMap F E) X.hom).inv
    (pullbackSymmetry_inv_comp_fst _ _)
  hom_inv_id := by
    apply Over.OverMorphism.ext
    exact Iso.hom_inv_id _
  inv_hom_id := by
    apply Over.OverMorphism.ext
    exact Iso.inv_hom_id _

theorem changeModel {U V : Over (Spec (.of F))} {Y : Over (Spec (.of K))}
    (N : Model U Y) (e : U ≅ V) :
    ∃ L : Model V Y, L.proj = N.proj ≫ e.hom.left := by
  let d := (Over.forget (Spec (.of K))).mapIso
    ((Over.pullback (fieldSpecMap F K)).mapIso e)
  have h : d.hom ≫ pullback.snd V.hom (fieldSpecMap F K) =
      pullback.snd U.hom (fieldSpecMap F K) := by
    exact pullback.lift_snd _ _ _
  have hf : d.hom ≫ pullback.fst V.hom (fieldSpecMap F K) =
      pullback.fst U.hom (fieldSpecMap F K) ≫ e.hom.left := by
    exact pullback.lift_fst _ _ _
  refine ⟨⟨N.iso ≪≫ d, ?_⟩, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, h, N.structural]
  · simp only [Model.proj, Iso.trans_hom, Category.assoc, hf]

/-- Simultaneous descent in the canonical pullback convention, so products
and group objects can be transported using the cartesian functor. -/
theorem descendBaseChangeGraph [Algebra.IsAlgebraic F K] {ι τ : Type*} [Finite τ]
    (s t : τ → ι) (X : ι → Over (Spec (.of F))) (Y : ι → Over (Spec (.of K)))
    [∀ i, CompactSpace (X i).left] [∀ i, QuasiSeparatedSpace (X i).left]
    [∀ i, LocallyOfFiniteType (X i).hom]
    (M : ∀ i, Model (X i) (Y i)) (a : ∀ j, Y (s j) ⟶ Y (t j)) :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∃ (L : ∀ i, Model ((Over.pullback (fieldSpecMap F E)).obj (X i)) (Y i))
        (b : ∀ j, (Over.pullback (fieldSpecMap F E)).obj (X (s j)) ⟶
          (Over.pullback (fieldSpecMap F E)).obj (X (t j))),
        (∀ i, (L i).proj ≫ pullback.fst (X i).hom (fieldSpecMap F E) = (M i).proj) ∧
        ∀ j, (a j).left ≫ (L (t j)).proj = (L (s j)).proj ≫ (b j).left := by
  obtain ⟨E, hE, N, b, hN, hb⟩ := descendModelGraph F K s t X Y M a
  let e (i : ι) := changeComparison F K E (X i)
  choose L hL using fun i => changeModel E K (N i) (e i)
  refine ⟨E, hE, L, fun j => (e (s j)).inv ≫ b j ≫ (e (t j)).hom, ?_, ?_⟩
  · intro i
    rw [hL, hN, Category.assoc, Category.assoc]
    change (modelIso F K (M i)).hom ≫ projection F K (X i).hom E ≫
      (pullbackSymmetry (fieldSpecMap F E) (X i).hom).hom ≫
        pullback.fst (X i).hom (fieldSpecMap F E) = (M i).proj
    simp only [pullbackSymmetry_hom_comp_fst, projection, baseProjection, pullback.lift_snd,
      modelIso, Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_snd, Model.proj]
  · intro j
    rw [hL, hL, ← Category.assoc, hb]
    change ((N (s j)).proj ≫ (b j).left) ≫ (e (t j)).hom.left =
      ((N (s j)).proj ≫ (e (s j)).hom.left) ≫
        (e (s j)).inv.left ≫ (b j).left ≫ (e (t j)).hom.left
    have hi : (e (s j)).hom.left ≫ (e (s j)).inv.left = 𝟙 _ :=
      ((Over.forget _).mapIso (e (s j))).hom_inv_id
    simp only [Category.assoc, reassoc_of% hi, Category.id_comp]

end
end Q484.Spread.Tower
