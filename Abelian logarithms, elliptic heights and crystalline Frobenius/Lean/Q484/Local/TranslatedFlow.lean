import Q484.Local.TranslationSquare
import Q484.Local.PointFlow
import Q484.Local.FlowNaturality

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Local
attribute [local instance] chartAlgebra

variable {K : Type*} [NormedField K] {ρ σ : Type*} [Fintype ρ] [Fintype σ]
    {A : Over (Spec (.of K))} [GrpObj A] {e d : fieldSource K ⟶ A}
    (C : RegularChart A e ρ) (D : RegularChart A d σ)
    (hC : IsAffineOpen C.U) (hD : IsAffineOpen D.U)

theorem translatedFlow (y : schemePoints A (fieldSource K))
    (h : C.U ≤ (pointTranslation y).left ⁻¹ᵁ D.U) (t : dualFieldSource K ⟶ A)
    (F : Γ(A.left, C.U) →ₐ[K] DualNumber Γ(A.left, C.U))
    (G : Γ(A.left, D.U) →ₐ[K] DualNumber Γ(A.left, D.U))
    (hf : Spec.map (CommRingCat.ofHom F.toRingHom) ≫ hC.fromSpec =
      (dualTranslate (affineChartPoint C hC) t).left)
    (hg : Spec.map (CommRingCat.ofHom G.toRingHom) ≫ hD.fromSpec =
      (dualTranslate (affineChartPoint D hD) t).left)
    (x u q : fieldSource K ⟶ A)
    (hx : pointSupport A x ∈ C.U) (hu : pointSupport A u ∈ C.U)
    (hq : pointSupport A q ∈ D.U) (z : K)
    (hs : ∀ a, chartEvaluation C u hu a = ∑' n : ℕ,
      chartEvaluation C x hx ((fun b => (F b).snd)^[n] a) * (n.factorial : K)⁻¹ * z ^ n)
    (ht : ∀ a, chartEvaluation D q hq a = ∑' n : ℕ,
      chartEvaluation D (x ≫ pointTranslation y) (h hx)
        ((fun b => (G b).snd)^[n] a) * (n.factorial : K)⁻¹ * z ^ n) :
    q = u ≫ pointTranslation y := by
  let φ := chartRestriction C D (pointTranslation y) h
  have inter (a : Γ(A.left, D.U)) (n : ℕ) :
      φ ((fun b => (G b).snd)^[n] a) = (fun b => (F b).snd)^[n] (φ a) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (fun b => (F b).snd)]
      exact (translationIntertwines C D hC hD y h t F G hf hg _).trans
        (congrArg (fun b => (F b).snd) ih)
  suffices eq : chartEvaluation D q hq =
      chartEvaluation D (u ≫ pointTranslation y) (h hu) by
    exact congrArg Subtype.val (chartEvaluation_injective D hD
      (a₁ := ⟨q, hq⟩) (a₂ := ⟨u ≫ pointTranslation y, h hu⟩) eq)
  apply AlgHom.ext
  intro a
  rw [ht, ← chartEvaluation_restrict C D (pointTranslation y) h u hu,
    AlgHom.comp_apply, hs]
  apply tsum_congr
  intro n
  rw [← chartEvaluation_restrict C D (pointTranslation y) h x hx, AlgHom.comp_apply]
  exact congrArg (fun b => chartEvaluation C x hx b * (n.factorial : K)⁻¹ * z ^ n)
    (inter a n)

end Q484.Local
