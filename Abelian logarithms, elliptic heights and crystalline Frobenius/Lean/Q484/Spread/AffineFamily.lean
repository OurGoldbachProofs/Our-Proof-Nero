import Q484.Spread.AffineScheme
import Q484.Spread.Model

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry

namespace Q484.Spread

variable {K : Type} [Field K] [CharZero K]

theorem enlargeModel {F E : IntermediateField ℚ K} (h : F ≤ E)
    {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))} (M : Model X Y) :
    Nonempty (Model (Over.mk (pullback.snd X.hom
      (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h).toRingHom)))) Y) := by
  let j := Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h).toRingHom)
  have hj : fieldSpecMap F K = fieldSpecMap E K ≫ j := by
    unfold fieldSpecMap
    dsimp only [j]
    rw [← Spec.map_comp]
    rfl
  have hm : ∃ e : Y.left ≅ pullback X.hom (fieldSpecMap F K),
      e.hom ≫ pullback.snd _ _ = Y.hom := ⟨M.iso, M.structural⟩
  rw [hj] at hm
  obtain ⟨e, he⟩ := hm
  refine ⟨⟨e ≪≫ (pullbackLeftPullbackSndIso X.hom j (fieldSpecMap E K)).symm, ?_⟩⟩
  change (e.hom ≫ (pullbackLeftPullbackSndIso X.hom j (fieldSpecMap E K)).inv) ≫
    pullback.snd (pullback.snd X.hom j) (fieldSpecMap E K) = Y.hom
  rw [Category.assoc, pullbackLeftPullbackSndIso_inv_snd_snd, he]

theorem affineFamilyDescent [Algebra.IsAlgebraic ℚ K] {ι : Type*} [Finite ι]
    (Y : ι → Over (Spec (.of K))) [∀ i, IsAffine (Y i).left]
    [∀ i, LocallyOfFiniteType (Y i).hom]
    (D : IntermediateField ℚ K) [FiniteDimensional ℚ D] :
    ∃ E : IntermediateField ℚ K, FiniteDimensional ℚ E ∧ D ≤ E ∧
      ∃ X : ι → Over (Spec (.of E)), (∀ i, IsAffine (X i).left) ∧
        (∀ i, LocallyOfFiniteType (X i).hom) ∧ Nonempty (∀ i, Model (X i) (Y i)) := by
  choose F hF H using fun i => affineSchemeDescent (Y i).hom
  choose T f ht hf he using H
  choose e he using he
  let E : IntermediateField ℚ K := D ⊔ ⨆ i, F i
  let : ∀ i, FiniteDimensional ℚ (F i) := hF
  have sub (i : ι) : F i ≤ E := le_sup_of_le_right (le_iSup F i)
  let j (i : ι) := Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (sub i)).toRingHom)
  refine ⟨E, inferInstance, le_sup_left, fun i => Over.mk (pullback.snd (f i) (j i)),
    fun i => ?_, fun i => ?_, ⟨fun i => ?_⟩⟩
  · change IsAffine (pullback (f i) (j i))
    infer_instance
  · change LocallyOfFiniteType (pullback.snd (f i) (j i))
    infer_instance
  · exact Classical.choice (enlargeModel (sub i) (X := Over.mk (f i)) (Y := Y i)
      ⟨e i, he i⟩)

end Q484.Spread
