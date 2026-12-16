import Q484.Geometry.UniversalKernel

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.Spread
open Q484.Geometry
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {n : ℕ} {T : Over (Spec (.of K))}

def coordinates (u : T ⟶ kernelTest K n) : Fin n → Γ(T.left, ⊤) :=
  fun i => u.left.appTop (kernelVars K n i)

open AlgebraicGeometry.AffineSpace in
theorem coordinates_injective : Function.Injective (coordinates (T := T) (n := n)) := by
  intro u v h
  apply Over.OverMorphism.ext
  apply (cancel_mono (SpecIso (Fin n) (.of K)).inv).mp
  apply AffineSpace.hom_ext
  · rw [Category.assoc, Category.assoc, SpecIso_inv_over]
    exact (Over.w u).trans (Over.w v).symm
  · intro i
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, CommRingCat.comp_apply, SpecIso_inv_appTop_coord]
    exact congrFun h i

def coordinateEquiv (T : Over (Spec (.of K))) (n : ℕ) :
    (T ⟶ kernelTest K n) ≃ (Fin n → Γ(T.left, ⊤)) :=
  Equiv.ofBijective coordinates ⟨coordinates_injective, fun v => by
    obtain ⟨g, hg⟩ := exists_kernelTest_map T v
    exact ⟨g, funext hg⟩⟩

def sourceArrow (T : Over (Spec (.of K))) : T ⟶ fieldSource K :=
  Over.homMk T.hom (Category.comp_id _)

theorem source_unique (a b : T ⟶ fieldSource K) : a = b := by
  apply Over.OverMorphism.ext
  exact (Category.comp_id _).symm.trans ((Over.w a).trans ((Over.w b).symm.trans
    (Category.comp_id _)))

variable {A : AbelianVariety K} (E : VectorExtension A)

def kernelArrow : kernelTest K E.degree ⟶ E.total :=
  (E.kernel _ (kernelVars K E.degree)).toMul

theorem kernelArrow_comp (u : T ⟶ kernelTest K E.degree) :
    u ≫ kernelArrow E = (E.kernel T (coordinates u)).toMul :=
  congrArg Additive.toMul (E.natural u (kernelVars K E.degree))

theorem kernelArrow_injective {u v : T ⟶ kernelTest K E.degree}
    (h : u ≫ kernelArrow E = v ≫ kernelArrow E) : u = v := by
  rw [kernelArrow_comp, kernelArrow_comp] at h
  exact coordinates_injective (E.faithful T (congrArg Additive.ofMul h))

theorem kernelArrow_factor (u : T ⟶ E.total) (hu : u ≫ E.projection = 1) :
    ∃ v : T ⟶ kernelTest K E.degree, v ≫ kernelArrow E = u := by
  obtain ⟨x, hx⟩ := (E.exactness T (Additive.ofMul u)).mp (congrArg Additive.ofMul hu)
  refine ⟨(coordinateEquiv T E.degree).symm x, ?_⟩
  rw [kernelArrow_comp]
  exact congrArg Additive.toMul ((congrArg (E.kernel T)
    ((coordinateEquiv T E.degree).apply_symm_apply x)).trans hx)

theorem kernelSquare :
    IsPullback (kernelArrow E) (sourceArrow _) E.projection (1 : fieldSource K ⟶ A.variety) := by
  have w : kernelArrow E ≫ E.projection =
      sourceArrow _ ≫ (1 : fieldSource K ⟶ A.variety) := by
    rw [MonObj.comp_one]
    exact congrArg Additive.toMul ((E.exactness _ _).mpr ⟨kernelVars K E.degree, rfl⟩)
  have h (s : PullbackCone E.projection (1 : fieldSource K ⟶ A.variety)) :=
    kernelArrow_factor E s.fst (s.condition.trans (MonObj.comp_one s.snd))
  exact IsPullback.of_isLimit (PullbackCone.IsLimit.mk w (fun s => (h s).choose)
    (fun s => (h s).choose_spec) (fun _ => source_unique _ _)
    (fun s _ h₁ _ => kernelArrow_injective E (h₁.trans (h s).choose_spec.symm)))

def kernelSchemeIso : kernelTest K E.degree ≅
    pullback E.projection (1 : fieldSource K ⟶ A.variety) :=
  (kernelSquare E).isoPullback

end
end Q484.Spread
