import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Q484.Spread

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

variable {I : Type u} [Category.{u} I] [IsCofiltered I]
  {S X Y B T : Scheme.{u}}

def baseProjection {b : B ⟶ S} {t : T ⟶ S} (p : B ⟶ T) (x : X ⟶ S)
    (h : p ≫ t = b) : pullback b x ⟶ pullback t x :=
  pullback.lift (pullback.fst b x ≫ p) (pullback.snd b x)
    (by rw [Category.assoc, h, pullback.condition])

variable (D : I ⥤ Scheme.{u}) (t : D ⟶ (Functor.const I).obj S)
  (c : Cone D) (hc : IsLimit c) (b : c.pt ⟶ S)
  (hb : ∀ i, c.π.app i ≫ t.app i = b)
  (x : X ⟶ S) (y : Y ⟶ S)

def overDiagram : I ⥤ Over S where
  obj i := Over.mk (t.app i)
  map {i j} f := Over.homMk (D.map f) (by simp)
  map_id i := by ext1; exact D.map_id i
  map_comp f g := by ext1; exact D.map_comp f g

def overDiagramCone : Cone (overDiagram D t) where
  pt := Over.mk b
  π.app i := Over.homMk (c.π.app i) (hb i)
  π.naturality i j f := by
    ext1
    change 𝟙 c.pt ≫ c.π.app j = c.π.app i ≫ D.map f
    rw [Category.id_comp, c.w f]

attribute [local instance] IsCofiltered.isConnected

include hc in
def overDiagramLimit : IsLimit (overDiagramCone D t c b hb) :=
  isLimitOfReflects (Over.forget S) hc

def modelTower : I ⥤ Scheme.{u} :=
  overDiagram D t ⋙ Over.pullback x ⋙ Over.forget X

def modelCone : Cone (modelTower D t x) :=
  (Over.forget X).mapCone ((Over.pullback x).mapCone (overDiagramCone D t c b hb))

include hc in
def modelLimit : IsLimit (modelCone D t c b hb x) :=
  isLimitOfPreserves (Over.forget X)
    (isLimitOfPreserves (Over.pullback x) (overDiagramLimit D t c hc b hb))

def modelStructure : modelTower D t x ⟶ (Functor.const I).obj S where
  app i := pullback.snd (t.app i) x ≫ x
  naturality i j f := by
    change pullback.lift _ _ _ ≫ pullback.snd (t.app j) x ≫ x =
      (pullback.snd (t.app i) x ≫ x) ≫ 𝟙 S
    rw [pullback.lift_snd_assoc, Category.comp_id]
    rfl

variable [IsAffine S] [∀ i, IsAffine (D.obj i)] [CompactSpace X]
  [QuasiSeparatedSpace X]

omit [IsCofiltered I] in
private theorem stageAffine (i : I) : IsAffineHom (t.app i) := by
  have : IsAffine ((Functor.const I).obj S |>.obj i) := ‹IsAffine S›
  exact isAffineHom_of_isAffine _

private theorem modelAffine {i j : I} (f : i ⟶ j) :
    IsAffineHom ((modelTower D t x).map f) := by
  have hi := stageAffine D t i
  have hj := stageAffine D t j
  have h : (modelTower D t x).map f ≫ pullback.snd (t.app j) x =
      pullback.snd (t.app i) x := by
    exact pullback.lift_snd _ _ _
  have : IsAffineHom ((modelTower D t x).map f ≫ pullback.snd (t.app j) x) := by
    rw [h]
    exact MorphismProperty.pullback_snd _ _ hi
  exact IsAffineHom.of_comp _ (pullback.snd (t.app j) x)

include hc in
/-- Morphisms over a limiting affine base descend to a common finite stage of
the given models. The two equalities assert linearity over that stage and
recovery of the original morphism under base change. -/
theorem descendMorphism [LocallyOfFinitePresentation y]
    (a : pullback b x ⟶ pullback b y) (ha : a ≫ pullback.fst b y = pullback.fst b x) :
    ∃ (i : I) (g : pullback (t.app i) x ⟶ pullback (t.app i) y),
      g ≫ pullback.fst (t.app i) y = pullback.fst (t.app i) x ∧
      baseProjection (c.π.app i) x (hb i) ≫ g =
        a ≫ baseProjection (c.π.app i) y (hb i) := by
  have hAff {i j : I} (f : i ⟶ j) : IsAffineHom ((modelTower D t x).map f) :=
    modelAffine D t x f
  have hC (i : I) : CompactSpace ((modelTower D t x).obj i) := by
    have hi := stageAffine D t i
    exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd (t.app i) x)
  have hQ (i : I) : QuasiSeparatedSpace ((modelTower D t x).obj i) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd (t.app i) x)
  have h : (modelCone D t c b hb x).π ≫ modelStructure D t x =
      (Functor.const I).map ((a ≫ pullback.snd b y) ≫ y) := by
    apply NatTrans.ext
    funext i
    change baseProjection (c.π.app i) x (hb i) ≫ pullback.snd (t.app i) x ≫ x =
      (a ≫ pullback.snd b y) ≫ y
    rw [baseProjection, pullback.lift_snd_assoc, Category.assoc,
      ← pullback.condition (f := b) (g := y), ← Category.assoc, ha, pullback.condition]
  obtain ⟨i, g, hg, hg'⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (modelTower D t x) (modelStructure D t x) y (modelCone D t c b hb x)
    (modelLimit D t c hc b hb x) (a ≫ pullback.snd b y) h
  change baseProjection (c.π.app i) x (hb i) ≫ g = a ≫ pullback.snd b y at hg
  change g ≫ y = pullback.snd (t.app i) x ≫ x at hg'
  refine ⟨i, pullback.lift (pullback.fst (t.app i) x) g
    (by rw [hg', pullback.condition]), pullback.lift_fst _ _ _, ?_⟩
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, baseProjection,
      reassoc_of% ha]
  · rw [Category.assoc, pullback.lift_snd, hg, Category.assoc, baseProjection,
      pullback.lift_snd]

include hc in
/-- Two stage maps inducing the same map to the target model agree after
passing to a sufficiently large finite extension. -/
theorem eventuallyEqualMorphism [LocallyOfFiniteType y] (i : I)
    (a a' : pullback (t.app i) x ⟶ pullback (t.app i) y)
    (ha : a ≫ pullback.fst (t.app i) y = pullback.fst (t.app i) x)
    (ha' : a' ≫ pullback.fst (t.app i) y = pullback.fst (t.app i) x)
    (he : baseProjection (c.π.app i) x (hb i) ≫ a =
      baseProjection (c.π.app i) x (hb i) ≫ a') :
    ∃ (j : I) (f : j ⟶ i), (modelTower D t x).map f ≫ a =
      (modelTower D t x).map f ≫ a' := by
  have hAff {i j : I} (f : i ⟶ j) : IsAffineHom ((modelTower D t x).map f) :=
    modelAffine D t x f
  have hC (i : I) : CompactSpace ((modelTower D t x).obj i) := by
    have hi := stageAffine D t i
    exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd (t.app i) x)
  have hw (g : pullback (t.app i) x ⟶ pullback (t.app i) y)
      (hg : g ≫ pullback.fst (t.app i) y = pullback.fst (t.app i) x) :
      (modelStructure D t x).app i = (g ≫ pullback.snd (t.app i) y) ≫ y := by
    change pullback.snd (t.app i) x ≫ x = _
    rw [Category.assoc, ← pullback.condition (f := t.app i) (g := y),
      ← Category.assoc, hg, pullback.condition]
  obtain ⟨j, f, hf⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (modelTower D t x) (modelStructure D t x) y (modelCone D t c b hb x)
    (modelLimit D t c hc b hb x) (i := i)
    (a ≫ pullback.snd (t.app i) y) (a' ≫ pullback.snd (t.app i) y)
    (hw a ha) (hw a' ha') (by
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (fun q => q ≫ pullback.snd (t.app i) y) he)
  refine ⟨j, f, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, ha, ha']
  · simpa only [Category.assoc] using hf

end
end Q484.Spread
