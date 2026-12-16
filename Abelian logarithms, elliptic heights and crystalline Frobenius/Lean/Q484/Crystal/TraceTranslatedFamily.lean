import Q484.Crystal.TraceTranslationLaw
import Q484.Crystal.TraceTranslateExpansion
import Q484.Crystal.TraceSmoothValuations
import Q484.Crystal.TraceCofiniteRegular

namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine Filter
variable {L U : Type*} [Field L] [Field U] [Algebra L U]
    [IsAlgClosed L] [DecidableEq L] [DecidableEq U]

theorem trace_translated_family (V : WeierstrassCurve L) [V.IsElliptic]
    (u v : U) [IsFractionRing (Algebra.adjoin L ({u,v} : Set U)) U]
    (hp : (V.map (algebraMap L U)).toAffine.Nonsingular u v)
    (f : U →ₐ[L] LaurentSeries L) (ou : (f u).order = -2) (ov : (f v).order = -3)
    (ext : ∀ a b : U →ₐ[L] U, a u = b u → a v = b v → a = b)
    (τ : V.toAffine.Point → U →ₐ[L] U)
    (action : ∀ P, ∀ b : Bool, τ P (if b then v else u) =
      affineCoords _ (Point.some u v hp + traceKernelPoint V U P) b) :
    ∃ F : V.toAffine.Point → U →ₐ[L] LaurentSeries L, F 0 = f ∧
      (∀ P Q z, F P (τ Q z) = F (P + Q) z) ∧
      (∀ x y : L, ∀ h : V.toAffine.Nonsingular x y,
        traceExpansion (F (Point.some x y h) u) x ∧ traceExpansion (F (Point.some x y h) v) y) ∧
      traceAffineValuations F (Algebra.adjoin L ({u,v} : Set U)) ∧
      (∀ z, ∀ᶠ P in cofinite, 0 ≤ (F P z).order) := by
  obtain ⟨zero,add⟩ := trace_translation_law V u v hp (trace_transcendental f u ou) ext τ action
  let F := fun P => f.comp (τ P)
  have h0 : F 0 = f := by unfold F; rw [zero]; rfl
  have hu : (F 0 u).order = -2 := by rw [h0,ou]
  have hv : (F 0 v).order = -3 := by rw [h0,ov]
  have tr (P Q : V.toAffine.Point) (z : U) : F P (τ Q z) = F (P + Q) z := by
    unfold F
    rw [add]
    rfl
  have ha : traceTranslateAgrees V.toAffine F u v hp := by
    intro x y h
    refine ⟨(V.toAffine.map_nonsingular (algebraMap L U).injective x y).mpr h,?_⟩
    intro b
    rw [h0]
    exact congrArg f (action (Point.some x y h) b)
  have h := trace_translate_expansion V.toAffine F u v hp hu hv ha
  let R := Algebra.adjoin L ({u,v} : Set U)
  let x : R := ⟨u,Algebra.subset_adjoin (by simp)⟩
  let y : R := ⟨v,Algebra.subset_adjoin (by simp)⟩
  have he := (equation_iff ..).mp hp.1
  exact ⟨F,h0,tr,h,trace_smooth_valuations V.toAffine F R x y rfl he h,
    trace_cofinite_regular_curve V.toAffine F R x y rfl he h hu⟩

end Q484.Crystal
