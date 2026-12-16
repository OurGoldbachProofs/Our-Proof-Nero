import Q484.Rank.ExtensionPullback
import Q484.Geometry.AbelianTopology

namespace Q484.Rank
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section

variable {K : Type} [Field K] {A B : AbelianVariety K}

theorem extensionLift_unique (E : VectorExtension B) (G : VectorExtension A)
    (f : B.variety ⟶ A.variety) [IsMonHom f] (hE : E.universal)
    (u v : E.total ⟶ G.total) [IsMonHom u] [IsMonHom v]
    (hu : u ≫ G.projection = E.projection ≫ f)
    (hv : v ≫ G.projection = E.projection ≫ f) : u = v := by
  obtain ⟨F,q,hq,h⟩ := extensionPullback G f
  have hp : IsMonHom F.projection := isMonHom_of_additive _ F.additive
  have he : IsMonHom E.projection := isMonHom_of_additive _ E.additive
  have hl (w : E.total ⟶ G.total) [IsMonHom w]
      (hw : w ≫ G.projection = E.projection ≫ f) :
      IsMonHom (h.lift E.projection w hw.symm) := by
    apply isMonHom_of_additive
    intro T x y
    let l := h.lift E.projection w hw.symm
    change (x.toMul * y.toMul) ≫ l = (x.toMul ≫ l) * (y.toMul ≫ l)
    have h₁ : l ≫ F.projection = E.projection := h.lift_fst _ _ _
    have h₂ : l ≫ q = w := h.lift_snd _ _ _
    apply h.hom_ext
    · rw [Category.assoc, h₁, MonObj.mul_comp, MonObj.mul_comp,
        Category.assoc, Category.assoc, h₁]
    · rw [Category.assoc, h₂, MonObj.mul_comp, MonObj.mul_comp,
        Category.assoc, Category.assoc, h₂]
  have h₁ := hl u hu
  have h₂ := hl v hv
  have eq : h.lift E.projection u hu.symm = h.lift E.projection v hv.symm := by
    apply (hE F).unique
    · exact ⟨h.lift_fst _ _ _, fun _ x y => MonObj.mul_comp x.toMul y.toMul _⟩
    · exact ⟨h.lift_fst _ _ _, fun _ x y => MonObj.mul_comp x.toMul y.toMul _⟩
  exact (h.lift_snd _ _ hu.symm).symm.trans
    ((congrArg (fun t => t ≫ q) eq).trans (h.lift_snd _ _ hv.symm))

def extensionMultiple (E : VectorExtension B) (m : ℤ) : E.total ⟶ E.total :=
  (m • Additive.ofMul (𝟙 E.total)).toMul

theorem extensionMultiple_apply (E : VectorExtension B) (m : ℤ)
    {T : Over (Spec (.of K))} (x : schemePoints E.total T) :
    x.toMul ≫ extensionMultiple E m = (m • x).toMul := by
  change (restrictPoints E.total x.toMul (m • Additive.ofMul (𝟙 E.total))).toMul = _
  have hx : restrictPoints E.total x.toMul (Additive.ofMul (𝟙 E.total)) = x :=
    congrArg Additive.ofMul (Category.comp_id x.toMul)
  rw [map_zsmul, hx]

instance extensionMultiple_isMonHom (E : VectorExtension B) (m : ℤ) :
    IsMonHom (extensionMultiple E m) := by
  apply isMonHom_of_additive
  intro T x y
  rw [extensionMultiple_apply, extensionMultiple_apply, extensionMultiple_apply, smul_add]
  rfl

theorem extensionMultiple_projection (E : VectorExtension B) (m : ℤ) :
    extensionMultiple E m ≫ E.projection = E.projection ≫ B.multiplication m := by
  have he := map_zsmul (E.project E.total) m (Additive.ofMul (𝟙 E.total))
  have hid : E.project E.total (Additive.ofMul (𝟙 E.total)) =
      Additive.ofMul E.projection := congrArg Additive.ofMul (Category.id_comp _)
  rw [hid] at he
  exact (congrArg Additive.toMul he).trans
    (B.multiplication_apply m (Additive.ofMul E.projection)).symm

theorem extensionLift_multiple (E : VectorExtension B) (G : VectorExtension A)
    (f : B.variety ⟶ A.variety) (g : A.variety ⟶ B.variety) [IsMonHom f] [IsMonHom g]
    (m : ℤ) (hfg : f ≫ g = B.multiplication m) (hE : E.universal) (hG : G.universal)
    (j : E.total ⟶ G.total) [IsMonHom j] (hj : j ≫ G.projection = E.projection ≫ f) :
    ∃ k : G.total ⟶ E.total, IsMonHom k ∧ k ≫ E.projection = G.projection ≫ g ∧
      j ≫ k = extensionMultiple E m := by
  obtain ⟨k,hk,hkg⟩ := extensionLift G E g hG
  refine ⟨k,hk,hkg,?_⟩
  apply extensionLift_unique E E (f ≫ g) hE
  · rw [Category.assoc, hkg, ← Category.assoc, hj, Category.assoc]
  · rw [hfg, extensionMultiple_projection]

end
end Q484.Rank

