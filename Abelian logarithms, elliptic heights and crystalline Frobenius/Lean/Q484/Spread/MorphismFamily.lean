import Q484.Spread.TowerMorphism
import Q484.Spread.Model

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry

namespace Q484.Spread.Tower
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

variable (F K : Type) [Field F] [Field K] [Algebra F K]

theorem enlargeArrow {P Q : Scheme.{0}} (x : P ⟶ Spec (.of F)) (y : Q ⟶ Spec (.of F))
    {D E : IntermediateField F K} (h : D ≤ E)
    (a : pullback (fieldSpecMap F K) x ⟶ pullback (fieldSpecMap F K) y)
    (ha : a ≫ pullback.fst _ y = pullback.fst _ x)
    (g : pullback (fieldSpecMap F D) x ⟶ pullback (fieldSpecMap F D) y)
    (hg : g ≫ pullback.fst _ y = pullback.fst _ x)
    (he : projection F K x D ≫ g = a ≫ projection F K y D) :
    ∃ k : pullback (fieldSpecMap F E) x ⟶ pullback (fieldSpecMap F E) y,
      k ≫ pullback.fst _ y = pullback.fst _ x ∧
      projection F K x E ≫ k = a ≫ projection F K y E := by
  let j := Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h).toRingHom)
  have hj : j ≫ fieldSpecMap F D = fieldSpecMap F E := by
    unfold fieldSpecMap
    dsimp only [j]
    rw [← Spec.map_comp]
    rfl
  have hj' : fieldSpecMap E K ≫ j = fieldSpecMap D K := by
    unfold fieldSpecMap
    dsimp only [j]
    rw [← Spec.map_comp]
    rfl
  let r := baseProjection j x hj
  have hr : projection F K x E ≫ r = projection F K x D := by
    apply pullback.hom_ext
    · simp only [projection, r, baseProjection, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, hj']
    · simp only [projection, r, baseProjection, Category.assoc, pullback.lift_snd]
  have hw : pullback.fst (fieldSpecMap F E) x ≫ fieldSpecMap F E =
      (r ≫ g ≫ pullback.snd (fieldSpecMap F D) y) ≫ y := by
    rw [Category.assoc, Category.assoc, ← pullback.condition (f := fieldSpecMap F D) (g := y),
      ← Category.assoc g, hg, ← Category.assoc r]
    dsimp only [r, baseProjection]
    rw [pullback.lift_fst, Category.assoc, hj]
  refine ⟨pullback.lift _ _ hw, pullback.lift_fst _ _ _, ?_⟩
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, projection, baseProjection, reassoc_of% ha]
  · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hr, ← Category.assoc, he]
    simp only [Category.assoc, projection, baseProjection, pullback.lift_snd]

theorem descendFamily [Algebra.IsAlgebraic F K] {τ : Type*} [Finite τ]
    {P Q : τ → Scheme.{0}} (x : ∀ i, P i ⟶ Spec (.of F))
    (y : ∀ i, Q i ⟶ Spec (.of F))
    [∀ i, CompactSpace (P i)] [∀ i, QuasiSeparatedSpace (P i)]
    [∀ i, LocallyOfFinitePresentation (y i)]
    (a : ∀ i, pullback (fieldSpecMap F K) (x i) ⟶ pullback (fieldSpecMap F K) (y i))
    (ha : ∀ i, a i ≫ pullback.fst _ (y i) = pullback.fst _ (x i)) :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∃ g : ∀ i, pullback (fieldSpecMap F E) (x i) ⟶ pullback (fieldSpecMap F E) (y i),
        (∀ i, g i ≫ pullback.fst _ (y i) = pullback.fst _ (x i)) ∧
        ∀ i, projection F K (x i) E ≫ g i = a i ≫ projection F K (y i) E := by
  choose D hD H using fun i => descend F K (x i) (y i) (a i) (ha i)
  choose g hg he using H
  let E := ⨆ i, D i
  let _ : ∀ i, FiniteDimensional F (D i) := hD
  choose k hk hk' using fun i => enlargeArrow F K (x i) (y i)
    (show D i ≤ E from le_iSup D i) (a i) (ha i) (g i) (hg i) (he i)
  exact ⟨E, inferInstance, k, hk, hk'⟩

private theorem comparePullback {S T B P : Scheme.{0}} {b : B ⟶ S}
    {t : T ⟶ S} (p : B ⟶ T) (x : P ⟶ S) (h : p ≫ t = b) :
    ∃ e : pullback b x ≅ pullback (pullback.fst t x) p,
      e.hom ≫ pullback.snd _ _ = pullback.fst b x ∧
      e.hom ≫ pullback.fst _ _ = baseProjection p x h := by
  subst b
  refine ⟨(pullbackRightPullbackFstIso t x p).symm ≪≫ pullbackSymmetry _ _, ?_, ?_⟩
  · simp
  · apply pullback.hom_ext
    · simp [baseProjection]
    · simp [baseProjection]

def modelIso {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))} (M : Model X Y) :
    Y.left ≅ pullback (fieldSpecMap F K) X.hom :=
  M.iso ≪≫ pullbackSymmetry _ _

theorem modelIso_fst {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))} (M : Model X Y) :
    (modelIso F K M).hom ≫ pullback.fst _ X.hom = Y.hom := by
  simp [modelIso, M.structural]

theorem remodel {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))} (M : Model X Y)
    (E : IntermediateField F K) :
    ∃ N : Model (Over.mk (pullback.fst (fieldSpecMap F E) X.hom)) Y,
      N.proj = (modelIso F K M).hom ≫ projection F K X.hom E := by
  have h : fieldSpecMap E K ≫ fieldSpecMap F E = fieldSpecMap F K := by
    unfold fieldSpecMap
    rw [← Spec.map_comp]
    rfl
  obtain ⟨e, he, he'⟩ := comparePullback (fieldSpecMap E K) X.hom h
  refine ⟨⟨modelIso F K M ≪≫ e, ?_⟩, ?_⟩
  · simp only [Over.mk_hom, Iso.trans_hom, Category.assoc, he, modelIso_fst]
  · simp only [Model.proj, Over.mk_hom, Iso.trans_hom, Category.assoc, he', projection]

def extendObject (E : IntermediateField F K) (X : Over (Spec (.of F))) :
    Over (Spec (.of E)) := Over.mk (pullback.fst (fieldSpecMap F E) X.hom)

theorem descendModelGraph [Algebra.IsAlgebraic F K] {ι τ : Type*} [Finite τ]
    (s t : τ → ι) (X : ι → Over (Spec (.of F))) (Y : ι → Over (Spec (.of K)))
    [∀ i, CompactSpace (X i).left] [∀ i, QuasiSeparatedSpace (X i).left]
    [∀ i, LocallyOfFiniteType (X i).hom]
    (M : ∀ i, Model (X i) (Y i)) (a : ∀ j, Y (s j) ⟶ Y (t j)) :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∃ (N : ∀ i, Model (extendObject F K E (X i)) (Y i))
        (b : ∀ j, extendObject F K E (X (s j)) ⟶ extendObject F K E (X (t j))),
        (∀ i, (N i).proj = (modelIso F K (M i)).hom ≫ projection F K (X i).hom E) ∧
        ∀ j, (a j).left ≫ (N (t j)).proj = (N (s j)).proj ≫ (b j).left := by
  let u (i : ι) := modelIso F K (M i)
  let v (j : τ) := (u (s j)).inv ≫ (a j).left ≫ (u (t j)).hom
  have hv (j : τ) : v j ≫ pullback.fst _ (X (t j)).hom =
      pullback.fst (fieldSpecMap F K) (X (s j)).hom := by
    dsimp only [v, u]
    rw [Category.assoc, Category.assoc, modelIso_fst, Over.w, ← modelIso_fst F K (M (s j)),
      Iso.inv_hom_id_assoc]
  obtain ⟨E, hE, g, hg, he⟩ := descendFamily F K
    (P := fun j => (X (s j)).left) (Q := fun j => (X (t j)).left)
    (fun j => (X (s j)).hom) (fun j => (X (t j)).hom) v hv
  choose N hN using fun i => remodel F K (M i) E
  refine ⟨E, hE, N, fun j => Over.homMk (g j) (hg j), hN, fun j => ?_⟩
  change (a j).left ≫ (N (t j)).proj = (N (s j)).proj ≫ g j
  rw [hN, hN, Category.assoc, he]
  simp only [v, u, Category.assoc, Iso.hom_inv_id_assoc]

theorem descendModelFamily [Algebra.IsAlgebraic F K] {ι τ : Type*} [Finite τ]
    (s t : τ → ι) (X : ι → Over (Spec (.of F))) (Y : ι → Over (Spec (.of K)))
    [∀ i, IsAffine (X i).left] [∀ i, LocallyOfFiniteType (X i).hom]
    (M : ∀ i, Model (X i) (Y i)) (a : ∀ j, Y (s j) ⟶ Y (t j)) :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∃ Z : ι → Over (Spec (.of E)), (∀ i, IsAffine (Z i).left) ∧
        (∀ i, LocallyOfFiniteType (Z i).hom) ∧
        ∃ (N : ∀ i, Model (Z i) (Y i)) (b : ∀ j, Z (s j) ⟶ Z (t j)),
          ∀ j, (a j).left ≫ (N (t j)).proj = (N (s j)).proj ≫ (b j).left := by
  obtain ⟨E, hE, N, b, _, h⟩ := descendModelGraph F K s t X Y M a
  refine ⟨E, hE, fun i => extendObject F K E (X i),
    fun i => ?_, fun i => ?_, N, b, h⟩
  · exact inferInstanceAs (IsAffine (pullback (fieldSpecMap F E) (X i).hom))
  · exact inferInstanceAs (LocallyOfFiniteType (pullback.fst (fieldSpecMap F E) (X i).hom))

end
end Q484.Spread.Tower
