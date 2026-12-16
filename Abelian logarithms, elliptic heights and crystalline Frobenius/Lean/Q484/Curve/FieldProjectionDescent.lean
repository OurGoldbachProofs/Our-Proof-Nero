import Q484.Curve.FieldDoubleReduced
import Q484.Spread.UniversalReflect
import Q484.TangentBase.Group
import Q484.Geometry.OrbitDense

namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [CharZero F] (W E : AbelianVariety F)
  (K : Type) [Field K] [Algebra F K] [IsAlgClosed K] [Algebra.IsAlgebraic F K]

def fieldActionArrow (σ : K ≃ₐ[F] K) :
    pullback W.variety.hom (fieldSpecMap F K) ⟶ pullback W.variety.hom (fieldSpecMap F K) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (galoisArrow σ).left) (by
    have hw : (galoisArrow σ).left ≫ fieldSpecMap F K = fieldSpecMap F K := Over.w _
    rw [Category.assoc, hw, pullback.condition])

def fieldPointAction (u : ambientBase W.variety K ⟶ ambientBase E.variety K)
    (x : W.pointsOver K) : E.pointsOver K :=
  Additive.ofMul (ambientForgetPoint (ambientBasePoint x.toMul ≫ u))

private theorem fieldActionInvariant (u : ambientBase W.variety K ⟶ ambientBase E.variety K)
    (equiv : ∀ (σ : K ≃ₐ[F] K) x, fieldPointAction W E K u (σ • x) = σ • fieldPointAction W E K u x)
    (σ : K ≃ₐ[F] K) :
    fieldActionArrow W K σ ≫ u.left ≫ pullback.fst E.variety.hom (fieldSpecMap F K) =
      u.left ≫ pullback.fst E.variety.hom (fieldSpecMap F K) := by
  let v := u.left ≫ pullback.fst E.variety.hom (fieldSpecMap F K)
  let a := fieldActionArrow W K σ
  have hw : v ≫ E.variety.hom = pullback.fst W.variety.hom (fieldSpecMap F K) ≫ W.variety.hom := by
    have h : u.left ≫ pullback.snd E.variety.hom (fieldSpecMap F K) =
        pullback.snd W.variety.hom (fieldSpecMap F K) := Over.w u
    unfold v
    rw [Category.assoc, pullback.condition, ← Category.assoc, h, pullback.condition]
  have : AlgebraicGeometry.IsReduced (pullback W.variety.hom (fieldSpecMap F K)) :=
    reduced_smooth_scheme (pullback.snd W.variety.hom (fieldSpecMap F K))
  have : LocallyOfFiniteType (ambientBase W.variety K).hom := by
    change LocallyOfFiniteType (pullback.snd W.variety.hom (fieldSpecMap F K))
    infer_instance
  have hdom : IsDominant (equalizer.ι (a ≫ v) v) := by
    refine ⟨(denseRange_pointSupport (ambientBase W.variety K)).mono ?_⟩
    rintro _ ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := (ambientPointEquiv W.variety K).surjective y
    let z : W.pointsOver K := Additive.ofMul x
    let b := (ambientBasePoint x).left
    have hb : b ≫ a = (galoisArrow σ).left ≫ (ambientBasePoint (σ⁻¹ • z).toMul).left := by
      apply pullback.hom_ext
      · have h : (galoisArrow σ).left ≫ (σ⁻¹ • z).toMul.left = x.left :=
          congrArg (fun w : W.pointsOver K => w.toMul.left) (smul_inv_smul σ z)
        simp only [b,a,fieldActionArrow,Category.assoc,pullback.lift_fst,ambientBasePoint_fst]
        exact h.symm
      · unfold b a fieldActionArrow
        rw [Category.assoc, Category.assoc, pullback.lift_snd, ← Category.assoc,
          ambientBasePoint_snd, ambientBasePoint_snd, Category.id_comp]
        exact (Category.comp_id (galoisArrow σ).left).symm
    have h := equiv σ (σ⁻¹ • z)
    rw [smul_inv_smul] at h
    have he : b ≫ a ≫ v = b ≫ v := by
      rw [← Category.assoc, hb]
      have h' := congrArg (fun w : E.pointsOver K => w.toMul.left) h.symm
      change (galoisArrow σ).left ≫ ((ambientBasePoint (σ⁻¹ • z).toMul).left ≫ u.left) ≫
        pullback.fst _ _ = (b ≫ u.left) ≫ pullback.fst _ _ at h'
      simpa only [v,Category.assoc] using h'
    refine ⟨equalizer.lift b he (⊥ : PrimeSpectrum K), ?_⟩
    exact congrArg (fun g : Spec (.of K) ⟶ (ambientBase W.variety K).left =>
      g (⊥ : PrimeSpectrum K)) (equalizer.lift_ι b he)
  refine ext_of_isDominant_of_isSeparated E.variety.hom ?_
    (equalizer.ι (a ≫ v) v) (equalizer.condition _ _)
  change (a ≫ v) ≫ _ = v ≫ _
  unfold a fieldActionArrow
  rw [Category.assoc, hw, ← Category.assoc, pullback.lift_fst]


theorem fieldProjectionDescent (u : ambientBase W.variety K ⟶ ambientBase E.variety K)
    [IsMonHom u]
    (equiv : ∀ (σ : K ≃ₐ[F] K) x, fieldPointAction W E K u (σ • x) = σ • fieldPointAction W E K u x) :
    ∃ f : W.variety ⟶ E.variety, IsMonHom f ∧
      (Over.pullback (fieldSpecMap F K)).map f = u := by
  let p := pullback.fst W.variety.hom (fieldSpecMap F K)
  let v := u.left ≫ pullback.fst E.variety.hom (fieldSpecMap F K)
  have hw : v ≫ E.variety.hom = p ≫ W.variety.hom := by
    have h : u.left ≫ pullback.snd E.variety.hom (fieldSpecMap F K) =
        pullback.snd W.variety.hom (fieldSpecMap F K) := Over.w u
    unfold v p
    rw [Category.assoc, pullback.condition, ← Category.assoc, h, pullback.condition]
  have h : Flat (fieldSpecMap F K) ∧ Surjective (fieldSpecMap F K) := by
    apply (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap F K))).mpr
    change (algebraMap F K).FaithfullyFlat
    exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  obtain ⟨_,_⟩ := h
  have : EffectiveEpi p := by unfold p; infer_instance
  have : AlgebraicGeometry.IsReduced (pullback p p : Scheme) := fieldDoubleReduced W K
  have he : pullback.fst p p ≫ v = pullback.snd p p ≫ v := by
    refine reduced_field_test _ _ E.variety.hom ?_ ?_
    · rw [Category.assoc (pullback.fst p p) v, Category.assoc (pullback.snd p p) v,
        hw, ← Category.assoc (pullback.fst p p) p, pullback.condition, Category.assoc]
    · intro L _ x
      rw [← Category.assoc x (pullback.fst p p) v, ← Category.assoc x (pullback.snd p p) v]
      let a := x ≫ pullback.fst p p
      let b := x ≫ pullback.snd p p
      have hab : a ≫ p = b ≫ p := by unfold a b; rw [Category.assoc, Category.assoc, pullback.condition]
      obtain ⟨σ,hσ⟩ := fieldEmbeddingsConjugate (F := F)
        (a ≫ pullback.snd W.variety.hom (fieldSpecMap F K))
        (b ≫ pullback.snd W.variety.hom (fieldSpecMap F K)) (by
          have hbase (t : Spec (.of L) ⟶ pullback W.variety.hom (fieldSpecMap F K)) :
              (t ≫ pullback.snd W.variety.hom (fieldSpecMap F K)) ≫ fieldSpecMap F K =
              (t ≫ p) ≫ W.variety.hom := by
            unfold p
            rw [Category.assoc, Category.assoc t (pullback.fst _ _), pullback.condition]
          exact (hbase a).trans ((congrArg (fun y => y ≫ W.variety.hom) hab).trans (hbase b).symm))
      have he : a ≫ fieldActionArrow W K σ = b := by
        apply pullback.hom_ext
        · rw [Category.assoc, fieldActionArrow, pullback.lift_fst]
          exact hab
        · rw [Category.assoc, fieldActionArrow, pullback.lift_snd, ← Category.assoc]
          exact hσ
      change a ≫ v = b ≫ v
      rw [← he, Category.assoc]
      exact congrArg (fun t => a ≫ t) (fieldActionInvariant W E K u equiv σ).symm
  obtain ⟨g, hg, _⟩ := descend_effective p v he
  have h : g ≫ E.variety.hom = W.variety.hom := by
    apply (cancel_epi p).mp
    rw [← Category.assoc, hg, hw]
  let f : W.variety ⟶ E.variety := Over.homMk g h
  have hf : (Over.pullback (fieldSpecMap F K)).map f = u := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans hg
    · exact (pullback.lift_snd _ _ _).trans (Over.w u).symm
  refine ⟨f,(Q484.Spread.baseChange_monHom_iff K f).mp ?_,hf⟩
  rw [hf]
  infer_instance

end
end Q484.Curve
