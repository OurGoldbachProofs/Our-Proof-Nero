import Q484.Local.TranslatedFlow
import Q484.Local.Overlap
import Q484.Local.TangentFlow

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Local
attribute [local instance] chartAlgebra

variable {K : Type*} [NormedField K] {ρ : Type*} [Fintype ρ]
    {A : Over (Spec (.of K))} [GrpObj A] {e : fieldSource K ⟶ A}
    (C : RegularChart A e ρ) (hC : IsAffineOpen C.U)
    {σ : Type*} [Fintype σ] {d : fieldSource K ⟶ A}
    (D : RegularChart A d σ) (hD : IsAffineOpen D.U)

theorem flowEvalCongr (x y : fieldSource K ⟶ A)
    (hx : pointSupport A x ∈ C.U) (hy : pointSupport A y ∈ C.U) (eq : x = y) :
    chartEvaluation C x hx = chartEvaluation C y hy := by
  subst y
  rfl

theorem translationZero :
    pointTranslation (0 : schemePoints A (fieldSource K)) = 𝟙 A := by
  have h := pointTranslation_test (𝟙 A) (0 : schemePoints A (fieldSource K))
  change 𝟙 A ≫ _ = (_ ≫ (1 : fieldSource K ⟶ A)) * 𝟙 A at h
  rwa [Category.id_comp, MonObj.comp_one, one_mul] at h

/- On the overlap, a radius depending on the translating point suffices
to identify the two trajectories as germs. -/
set_option maxHeartbeats 600000 in
theorem flowTranslationGerm (p : ℕ) [Fact p.Prime] [CompleteSpace K] [CharZero K]
    [NormedAlgebra ℚ_[p] K] [LocallyOfFiniteType A.hom]
    (he : e = 1) (v : lieSpace A e) (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (y : schemePoints A (fieldSource K))
    (hy : pointSupport A (e ≫ pointTranslation y) ∈ D.U)
    (H : Γ(A.left, D.U) →ₐ[K] DualNumber Γ(A.left, D.U))
    (hh : Spec.map (CommRingCat.ofHom H.toRingHom) ≫ hD.fromSpec =
      (dualTranslate (affineChartPoint D hD) (tangentOver v)).left)
    (F : Γ(A.left, C.U) →ₐ[K] DualNumber Γ(A.left, C.U))
    (hf : Spec.map (CommRingCat.ofHom F.toRingHom) ≫ hC.fromSpec =
      (dualTranslate (affineChartPoint C hC) (tangentOver v)).left) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : K, ‖z‖ < δ →
    ∀ (a b : fieldSource K ⟶ A) (ha : pointSupport A a ∈ C.U) (hb : pointSupport A b ∈ D.U),
    (∀ f, chartEvaluation C a ha f = ∑' n : ℕ,
      chartEvaluation C e C.he ((fun s => (F s).snd)^[n] f) * (n.factorial : K)⁻¹ * z ^ n) →
    (∀ f, chartEvaluation D b hb f = ∑' n : ℕ,
      chartEvaluation D (e ≫ pointTranslation y) hy ((fun s => (H s).snd)^[n] f) *
        (n.factorial : K)⁻¹ * z ^ n) →
    b = a ≫ pointTranslation y := by
  obtain ⟨κ, inst, V, hV, h₁, h₂, gen⟩ := affine_overlap C D (pointTranslation y) e C.he hy
  let w := fun i => ‖V.evalK e V.he i‖ + 1
  have hw : ∀ i, 0 < w i := fun i => by unfold w; positivity
  obtain ⟨G, hg, _, δ, hd, flow⟩ := tangentFlow V hV p he v ultra w hw gen
  refine ⟨δ, hd, fun z hz a b ha hb ea eb => ?_⟩
  obtain ⟨u, _, hu⟩ := flow e V.he (fun i => le_add_of_nonneg_right zero_le_one) z hz
  have b' := translatedFlow V D hV hD y h₂ (tangentOver v) G H hg hh
    e u.val b V.he u.property hb z hu eb
  have h₀ : V.U ≤ (pointTranslation (0 : schemePoints A (fieldSource K))).left ⁻¹ᵁ C.U := by
    rw [translationZero]
    simpa using h₁
  have a' := translatedFlow V C hV hC 0 h₀ (tangentOver v) G F hg hf
    e u.val a V.he u.property ha z hu
  have ae : chartEvaluation C (e ≫ pointTranslation 0) (h₀ V.he) =
      chartEvaluation C e C.he :=
    flowEvalCongr C _ _ _ _ ((congrArg (fun q : A ⟶ A => e ≫ q) translationZero).trans
      (Category.comp_id e))
  rw [ae, translationZero, Category.comp_id] at a'
  exact b'.trans (congrArg (fun q => q ≫ pointTranslation y) (a' ea).symm)

end Q484.Local


