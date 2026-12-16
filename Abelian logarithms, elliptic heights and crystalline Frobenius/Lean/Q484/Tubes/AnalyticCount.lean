import Q484.Tubes.RealLabels
import Q484.Tubes.RealAnalyticBox
import Q484.Tubes.RealGrid
import Q484.Tubes.NonzeroGerm
import Q484.Tubes.LabelNorm

namespace Q484.Tubes
open MeasureTheory Filter Topology
open scoped TensorProduct NNReal

theorem analytic_polar_count {g : ℕ} {V G : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup G] (exp : V →+ G) (basis : Module.Basis (Fin (g+1)) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] V)
    (inc : ∀ z : exp.ker, comparison (1 ⊗ₜ[ℤ] z) = (z : V)) (w : G → ℝ)
    (hne : ∃ x, w (label exp basis comparison x) ≠ 0)
    (hloc : ∀ x : Fin (g+1) → ℝ,
      ∃ (m : (Fin (g+1) → ℝ) → ℝ) (h : (Fin (g+1) → ℂ) → ℂ),
      ContDiffAt ℝ 1 m x ∧ 0 < m x ∧ AnalyticAt ℂ h (complexify x) ∧
      ∀ᶠ y in 𝓝 x, w (label exp basis comparison y) = m y * ‖h (complexify y)‖)
    (b : Fin (g+1) → ℝ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (N : ℕ) (R η : ℝ), 0 < N → 1 ≤ R →
      η ≤ (R ^ c)⁻¹ → 1 / (N : ℝ) ≤ η →
      ∀ a : ℝ, |a| ≤ 1 →
      ∀ (H : Type) [Fintype H] (e : H ≃ (Fin (g+1) → Fin N)),
      (polarRows e (w ∘ label exp basis comparison) b a η).card ≤
        ⌊K * (R ^ A)⁻¹ * (N : ℝ)^(g+1)⌋₊ := by
  let f := w ∘ label exp basis comparison
  have hg : ∀ x, ¬ f =ᶠ[𝓝 x] 0 := by
    apply nonzero_germ f _ hne
    intro x
    obtain ⟨m,h,hm,hp,ha,he⟩ := hloc x
    exact ⟨m, h ∘ complexify, analytic_real_labels (x := x) (h := h) ha,
      (hm.continuousAt.eventually (lt_mem_nhds hp)).and he⟩
  obtain ⟨L,hL⟩ := label_lipschitz exp basis comparison inc w (fun x => by
    obtain ⟨m,h,hm,_,ha,he⟩ := hloc x
    have hr := analytic_real_labels (x := x) (h := h) ha
    exact ⟨m,h ∘ complexify,hm,hr.contDiffAt,he⟩)
  apply real_polarRows_card (X := Fin g → ℝ) f b ‖b‖ L A
    (fun k => by simpa only [Real.norm_eq_abs] using norm_le_pi_norm b k)
    (norm_nonneg _) L.coe_nonneg hA
  · intro x y
    exact (le_abs_self (f x - f y)).trans (by rw [← Real.dist_eq]; exact hL.dist_le_mul x y)
  · intro y _
    obtain ⟨m,h,hm,hp,ha,he⟩ := hloc y
    exact real_analytic_box f hL.continuous.measurable y h ha (hg y)
      m hm.continuousAt hp he

end Q484.Tubes

