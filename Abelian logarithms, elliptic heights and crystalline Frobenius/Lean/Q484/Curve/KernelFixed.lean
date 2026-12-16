import Q484.Curve.AbsoluteFive
import Q484.Curve.GlobalEmbeddings
import Q484.Curve.KernelEmbedding

namespace Q484.Curve
open WeierstrassCurve.Affine
noncomputable section
private abbrev Cbar := AlgebraicClosure ℚ

section
variable (absoluteFive : (Cbar ≃ₐ[ℚ] Cbar) →* Equiv.Perm (Fin 5))
  (absoluteFiveApply : ∀ (σ : Cbar ≃ₐ[ℚ] Cbar) (i : Fin 5),
    algebraicFive (absoluteFive σ i) = σ.toAlgHom.comp (algebraicFive i))
include absoluteFiveApply
private theorem zeroCoordinate (x : Cbar)
    (h : ∀ σ : Cbar ≃ₐ[ℚ] Cbar, absoluteFive σ 0 = 0 → σ x = x) :
    x ∈ Set.range (algebraicFiveMap 0) := by
  let E := (algebraicFive 0).fieldRange
  change x ∈ E
  rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
  intro σ hσ
  apply h σ
  apply algebraicFive.injective
  rw [absoluteFiveApply]
  apply AlgHom.ext
  intro z
  exact hσ ⟨algebraicFive 0 z, z, rfl⟩

variable [DecidableEq DescentField] [DecidableEq Cbar]
private theorem zeroPoint (P : (descentCurve Cbar).Point)
    (fixed : ∀ σ : Cbar ≃ₐ[ℚ] Cbar, absoluteFive σ 0 = 0 →
      descentPointMap σ.toRingEquiv.toRingHom P = P) :
    ∃ Q, descentPointMap (algebraicFiveMap 0) Q = P := by
  cases P with
  | zero => exact ⟨0, rfl⟩
  | some x y h =>
    have xy (σ : Cbar ≃ₐ[ℚ] Cbar) (hσ : absoluteFive σ 0 = 0) : σ x = x ∧ σ y = y := by
      have he := fixed σ hσ
      rw [descentPointMap_some, Point.some.injEq] at he
      exact he
    have hx := zeroCoordinate absoluteFive absoluteFiveApply x (fun σ hσ => (xy σ hσ).1)
    have hy := zeroCoordinate absoluteFive absoluteFiveApply y (fun σ hσ => (xy σ hσ).2)
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    have eq : v^2 = u^3-u := by
      apply (algebraicFiveMap 0).injective
      simpa using (descentCurveEquation _ _).mp h.1
    exact ⟨.some u v (equation_iff_nonsingular.mp ((descentCurveEquation _ _).mpr eq)),rfl⟩

theorem kernelEmbedding_fixed_of_action
    (absoluteFiveSurjective : Function.Surjective absoluteFive)
    (absoluteFiveMap : ∀ (σ : Cbar ≃ₐ[ℚ] Cbar) (i : Fin 5),
      σ.toRingEquiv.toRingHom.comp (algebraicFiveMap i) = algebraicFiveMap (absoluteFive σ i))
    (x : geometricTrace (descentCurve Cbar).Point) :
    x ∈ (kernelEmbedding globalPointTrace algebraicFiveMap
      (globalPointTrace_sum algebraicFive)).range ↔
    ∀ (σ : Cbar ≃ₐ[ℚ] Cbar) (j : Fin 5),
      descentPointMap σ.toRingEquiv.toRingHom (x.val j) = x.val (absoluteFive σ j) := by
  constructor
  · rintro ⟨P, rfl⟩ σ j
    change descentPointMap _ (descentPointMap (algebraicFiveMap j) P.val) =
      descentPointMap (algebraicFiveMap (absoluteFive σ j)) P.val
    rw [descentPointMap_comp, absoluteFiveMap]
  intro h
  obtain ⟨P,hP⟩ := zeroPoint absoluteFive absoluteFiveApply (x.val 0) (fun σ hσ => by rw [h, hσ])
  have he (i : Fin 5) : descentPointMap (algebraicFiveMap i) P = x.val i := by
    obtain ⟨σ,hσ⟩ := absoluteFiveSurjective (Equiv.swap 0 i)
    have hi : absoluteFive σ 0 = i := by rw [hσ, Equiv.swap_apply_left]
    have h0 := h σ 0
    rw [← hP, descentPointMap_comp, absoluteFiveMap, hi] at h0
    exact h0
  have ht : globalPointTrace P = 0 := by
    apply descentPointMap_injective (algebraMap ℚ Cbar)
    rw [globalPointTrace_sum algebraicFive, map_zero]
    change ∑ i, descentPointMap (algebraicFiveMap i) P = 0
    simp only [he]
    exact x.property
  exact ⟨⟨P,ht⟩, Subtype.ext (funext he)⟩

end
variable [DecidableEq DescentField] [DecidableEq Cbar]

theorem kernelEmbedding_absolute_fixed (x : geometricTrace (descentCurve Cbar).Point) :
    x ∈ (kernelEmbedding globalPointTrace algebraicFiveMap
      (globalPointTrace_sum algebraicFive)).range ↔
    ∀ (σ : Cbar ≃ₐ[ℚ] Cbar) (j : Fin 5),
      descentPointMap σ.toRingEquiv.toRingHom (x.val j) = x.val (absoluteFive σ j) :=
  kernelEmbedding_fixed_of_action absoluteFive absoluteFiveApply absoluteFiveSurjective
    absoluteFiveMap x

end
end Q484.Curve


