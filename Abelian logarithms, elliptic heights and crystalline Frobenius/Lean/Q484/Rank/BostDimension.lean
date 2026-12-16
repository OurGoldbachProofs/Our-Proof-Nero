import Q484.Rank.ExtensionDimension

namespace Q484.Rank
open CategoryTheory Q484.Geometry Q484.Geometry.VectorExtension
open scoped CategoryTheory.MonObj
variable {K : Type} [Field K] {A : AbelianVariety K}

/-- The extension classification with the dimension of its class space specified. -/
def BostDimension (A : AbelianVariety K) : Prop :=
  let d := Module.finrank K (lieSpace A.variety A.origin)
  ∃ cl : ∀ E : VectorExtension A, (Fin d → K) →ₗ[K] E.kernelCoordinates,
    (∀ (n : ℕ) (c : (Fin d → K) →ₗ[K] (Fin n → K)), ∃ (E : VectorExtension A)
      (j : (Fin n → K) ≃ₗ[K] E.kernelCoordinates), cl E = j.toLinearMap.comp c) ∧
    ∀ E F : VectorExtension A, ∃ a : arrows E F ≃ classMaps cl E F,
      ∀ (f : arrows E F) (x : E.kernelCoordinates),
        (E.kernelPoint x).toMul ≫ f.val = (F.kernelPoint ((a f).val x)).toMul

theorem BostDimension.classification (h : BostDimension A) : BostClassification A :=
  ⟨Module.finrank K (lieSpace A.variety A.origin), h⟩

private theorem universal_class_maps {d : ℕ}
    (cl : ∀ E : VectorExtension A, (Fin d → K) →ₗ[K] E.kernelCoordinates)
    (E F : VectorExtension A) (hu : E.universal) (a : arrows E F ≃ classMaps cl E F) :
    ∃ u : classMaps cl E F, ∀ v, v = u := by
  obtain ⟨f,hf,uniq⟩ := hu F
  let w : arrows E F := ⟨f, isMonHom_of_additive f hf.2, hf.1⟩
  refine ⟨a w, fun v => ?_⟩
  obtain ⟨g, rfl⟩ := a.surjective v
  apply congrArg a
  have : IsMonHom g.val := g.property.1
  exact Subtype.ext (uniq g.val ⟨g.property.2, fun _ x y => MonObj.mul_comp x.toMul y.toMul g.val⟩)

theorem BostDimension.degree (h : BostDimension A) (E : VectorExtension A)
    (hu : E.universal) : E.degree = Module.finrank K (lieSpace A.variety A.origin) := by
  let d := Module.finrank K (lieSpace A.variety A.origin)
  obtain ⟨cl, realize, corr⟩ := h
  obtain ⟨F,j,hj⟩ := realize d LinearMap.id
  have hj' : cl F = j.toLinearMap := by simpa using hj
  obtain ⟨a,_⟩ := corr E F
  obtain ⟨u,_⟩ := universal_class_maps cl E F hu a
  let r := j.symm.toLinearMap.comp u.val
  have hl (x : Fin d → K) : r (cl E x) = x := by
    change j.symm ((u.val.comp (cl E)) x) = x
    rw [u.property, hj']
    exact j.symm_apply_apply x
  obtain ⟨b,_⟩ := corr E E
  obtain ⟨w,hw⟩ := universal_class_maps cl E E hu b
  let v : classMaps cl E E := ⟨(cl E).comp r, by
    apply LinearMap.ext
    intro x
    exact congrArg (cl E) (hl x)⟩
  have hv : v = (⟨LinearMap.id, rfl⟩ : classMaps cl E E) := (hw v).trans (hw _).symm
  have hr (y : E.kernelCoordinates) : cl E (r y) = y :=
    congrArg (fun q : classMaps cl E E => q.val y) hv
  let e := LinearEquiv.ofBijective (cl E)
    (show Function.Bijective (cl E) from
      ⟨Function.LeftInverse.injective hl, Function.RightInverse.surjective hr⟩)
  simpa only [kernelCoordinates, Module.finrank_pi, Fintype.card_fin] using e.finrank_eq.symm

theorem BostDimension.parameter_dimension (h : BostDimension A) (E : VectorExtension A)
    (hu : E.universal) {n : ℕ} (C : E.parameters (Fin n)) (hC : E.goodParameters C) :
    n = 2 * Module.finrank K (lieSpace A.variety A.origin) :=
  extension_parameter_double E C hC (h.degree E hu)

end Q484.Rank

