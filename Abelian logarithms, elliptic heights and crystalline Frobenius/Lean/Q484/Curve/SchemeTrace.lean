import Q484.Curve.KernelFixed
import Q484.Curve.KernelFour
import Q484.Rank.BaseGalois
import Q484.Division.Descent

namespace Q484.Curve
open Q484.Geometry Q484.Readout CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section

local notation "Ω" => AlgebraicClosure ℚ
variable (A : AbelianVariety ℚ)

theorem schemeTrace_descent (x : A.pointsOver Ω) (h : ∀ σ : Ω ≃ₐ[ℚ] Ω, σ • x = x) :
    ∃ y, A.extend Ω y = x := by
  let H := (⊥ : IntermediateField ℚ Ω).fixingSubgroup
  let E := IntermediateField.fixedField H
  obtain ⟨y, hy⟩ := Q484.Division.descendFixed A.variety H x (fun σ _ => h σ)
  have he : E = ⊥ := InfiniteGalois.fixedField_fixingSubgroup _
  have hs : Function.Surjective (algebraMap ℚ E) := by
    intro z
    have hz : z.val ∈ (⊥ : IntermediateField ℚ Ω) := he ▸ z.property
    obtain ⟨q,hq⟩ := hz
    exact ⟨q, Subtype.ext hq⟩
  let f := RingEquiv.ofBijective (algebraMap ℚ E) ⟨(algebraMap ℚ E).injective,hs⟩
  let g := Spec.map (CommRingCat.ofHom f.symm.toRingHom)
  have hg : fieldSpecMap ℚ Ω ≫ g = fieldSpecMap E Ω := by
    unfold g fieldSpecMap
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext z
    exact congrArg (fun u : E => u.val) (f.apply_symm_apply z)
  have hw : (g ≫ y.toMul.left) ≫ A.variety.hom = 𝟙 (Spec (.of ℚ)) := by
    have : Epi (fieldSpecMap ℚ Ω) := fieldSpecMap_epi _ _
    apply (cancel_epi (fieldSpecMap ℚ Ω)).mp
    rw [← Category.assoc, ← Category.assoc, hg, Category.comp_id]
    exact (Over.w (towerPoints ℚ E Ω A.variety y).toMul)
  refine ⟨Additive.ofMul (Over.homMk (g ≫ y.toMul.left) hw), ?_⟩
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change fieldSpecMap ℚ Ω ≫ g ≫ y.toMul.left = x.toMul.left
  rw [← Category.assoc, hg]
  exact congrArg (fun t : A.pointsOver Ω => t.toMul.left) hy

variable [DecidableEq DescentField] [DecidableEq Ω]
  (e : A.pointsOver Ω ≃+ geometricTrace (descentCurve Ω).Point)
  (he : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (x : A.pointsOver Ω) (j : Fin 5),
    descentPointMap σ.toRingEquiv.toRingHom ((e x).val j) =
      (e (σ • x)).val (absoluteFive σ j))

include he in
theorem schemeTrace_range :
    (e.toAddMonoidHom.comp (A.extend Ω)).range = quinticTraceGroup := by
  ext x
  rw [quinticTraceGroup, kernelEmbedding_absolute_fixed]
  constructor
  · rintro ⟨y,rfl⟩ σ j
    change descentPointMap _ ((e (A.extend Ω y)).val j) = (e (A.extend Ω y)).val _
    rw [he, show σ • A.extend Ω y = A.extend Ω y from smul_extendPoints σ y]
  intro hx
  have hf : ∀ σ : Ω ≃ₐ[ℚ] Ω, σ • e.symm x = e.symm x := by
    intro σ
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    funext j
    obtain ⟨i,rfl⟩ := (absoluteFive σ).surjective j
    rw [← he, e.apply_symm_apply, hx]
  obtain ⟨y,hy⟩ := schemeTrace_descent A _ hf
  exact ⟨y, (congrArg e hy).trans (e.apply_symm_apply x)⟩

def schemeTraceEquiv : A.points ≃+ quinticTraceGroup := by
  let f := e.toAddMonoidHom.comp (A.extend Ω)
  have hr : f.range = quinticTraceGroup := schemeTrace_range A e he
  let g := f.codRestrict quinticTraceGroup (fun x => by rw [← hr]; exact ⟨x,rfl⟩)
  apply AddEquiv.ofBijective g
  constructor
  · intro x y h
    exact A.extend_injective Ω (e.injective (congrArg Subtype.val h))
  · intro y
    obtain ⟨x,hx⟩ := (show y.val ∈ f.range by rw [hr]; exact y.property)
    exact ⟨x, Subtype.ext hx⟩

include he in
theorem schemeTrace_rank :
    Module.finrank ℤ A.points = Module.finrank ℤ quinticTraceGroup := by
  let d := schemeTraceEquiv A e he
  exact (LinearEquiv.ofBijective d.toAddMonoidHom.toIntLinearMap d.bijective).finrank_eq

end
end Q484.Curve
