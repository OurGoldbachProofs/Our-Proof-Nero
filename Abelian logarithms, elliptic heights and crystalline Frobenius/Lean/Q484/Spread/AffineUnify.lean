import Q484.Spread.AffineFamily
import Q484.Spread.Fpqc

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry

namespace Q484.Spread
noncomputable section

variable {K : Type} [Field K] [CharZero K]

def stageMap {F E : IntermediateField ℚ K} (h : F ≤ E) :
    Spec (.of E) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h).toRingHom)

def enlargeObject {F E : IntermediateField ℚ K} (h : F ≤ E) (X : Over (Spec (.of F))) :
    Over (Spec (.of E)) := Over.mk (pullback.snd X.hom (stageMap h))

theorem enlargeModelWithProjection {F E : IntermediateField ℚ K} (h : F ≤ E)
    {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))} (M : Model X Y) :
    ∃ N : Model (enlargeObject h X) Y,
      N.proj ≫ pullback.fst X.hom (stageMap h) = M.proj := by
  have ht : fieldSpecMap E K ≫ stageMap h = fieldSpecMap F K := by
    unfold fieldSpecMap stageMap
    rw [← Spec.map_comp]
    rfl
  have hc : M.proj ≫ X.hom = (Y.hom ≫ fieldSpecMap E K) ≫ stageMap h := by
    rw [M.comm, Category.assoc, ht]
  let p := pullback.lift M.proj (Y.hom ≫ fieldSpecMap E K) hc
  have hp : IsPullback p Y.hom (pullback.snd X.hom (stageMap h)) (fieldSpecMap E K) := by
    apply IsPullback.of_right _ (pullback.lift_snd _ _ hc)
      (IsPullback.of_hasPullback X.hom (stageMap h))
    rw [pullback.lift_fst, ht]
    exact M.cartesian
  refine ⟨⟨hp.isoPullback, hp.isoPullback_hom_snd⟩, ?_⟩
  change (hp.isoPullback.hom ≫ pullback.fst _ _) ≫ pullback.fst _ _ = M.proj
  rw [hp.isoPullback_hom_fst]
  exact pullback.lift_fst _ _ hc

variable {ι : Type*} [Finite ι]

theorem unifyModels (Y : ι → Over (Spec (.of K))) (F : ι → IntermediateField ℚ K)
    [∀ i, FiniteDimensional ℚ (F i)] (X : ∀ i, Over (Spec (.of (F i))))
    (M : ∀ i, Model (X i) (Y i)) (D : IntermediateField ℚ K) [FiniteDimensional ℚ D] :
    ∃ E : IntermediateField ℚ K, FiniteDimensional ℚ E ∧ D ≤ E ∧
      ∃ (h : ∀ i, F i ≤ E) (N : ∀ i, Model (enlargeObject (h i) (X i)) (Y i)),
        ∀ i, (N i).proj ≫ pullback.fst (X i).hom (stageMap (h i)) = (M i).proj := by
  let E : IntermediateField ℚ K := D ⊔ ⨆ i, F i
  have h (i : ι) : F i ≤ E := le_sup_of_le_right (le_iSup F i)
  choose N hn using fun i => enlargeModelWithProjection (h i) (M i)
  exact ⟨E, inferInstance, le_sup_left, h, N, hn⟩

theorem commonNumberField (Y : ι → Over (Spec (.of K)))
    (H : ∀ i, ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧
      ∃ X : Over (Spec (.of F)), Nonempty (Model X (Y i)))
    (D : IntermediateField ℚ K) [FiniteDimensional ℚ D] :
    ∃ E : IntermediateField ℚ K, FiniteDimensional ℚ E ∧ D ≤ E ∧
      ∃ X : ι → Over (Spec (.of E)), Nonempty (∀ i, Model (X i) (Y i)) := by
  choose F hF X hX using H
  obtain ⟨E, hE, hD, h, N, _⟩ := unifyModels Y F X (fun i => Classical.choice (hX i)) D
  exact ⟨E, hE, hD, fun i => enlargeObject (h i) (X i), ⟨N⟩⟩

end
end Q484.Spread
