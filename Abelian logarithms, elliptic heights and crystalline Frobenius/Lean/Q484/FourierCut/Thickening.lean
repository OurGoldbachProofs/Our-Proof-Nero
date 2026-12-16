import Mathlib

namespace Q484.FourierCut
open Filter Topology

set_option maxHeartbeats 600000 in
theorem thickening_chart_inputs {d : ℕ} {η ρ B : ℝ}
    {Ω : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℂ}
    (G : (Fin d → ℝ) → (Fin d → ℂ) → ℂ) (hρ : 0 < ρ)
    (h : ∀ x, η < Metric.infDist x Ωᶜ →
      AnalyticOnNhd ℂ (G x) (Metric.closedBall (fun j => (x j : ℂ)) ρ) ∧
      (∀ z ∈ Metric.closedBall (fun j => (x j : ℂ)) ρ, ‖G x z‖ ≤ B) ∧
      F =ᶠ[𝓝 x] (fun y => G x (fun j => (y j : ℂ)))) :
    (∀ x, η < Metric.infDist x Ωᶜ → ContinuousAt F x) ∧
    (∀ x, η < Metric.infDist x Ωᶜ → ‖F x‖ ≤ B) ∧
    (∀ (y : Fin d → ℝ) (i : Fin d) (t : ℝ),
      η < Metric.infDist (y + Pi.single i t) Ωᶜ →
      ∃ g : ℂ → ℂ, DiffContOnCl ℂ g (Metric.ball (t : ℂ) ρ) ∧
        (∀ z ∈ Metric.sphere (t : ℂ) ρ, ‖g z‖ ≤ B) ∧
        (fun s : ℝ => F (y + Pi.single i s)) =ᶠ[𝓝 t] (fun s : ℝ => g s)) ∧
    (∀ x, η < Metric.infDist x Ωᶜ →
      AnalyticAt ℂ (G x) (fun j => (x j : ℂ)) ∧
      F =ᶠ[𝓝 x] (fun y => G x (fun j => (y j : ℂ)))) := by
  refine ⟨?_, ?_, ?_, fun x hx =>
    ⟨(h x hx).1 _ (Metric.mem_closedBall_self hρ.le), (h x hx).2.2⟩⟩
  · intro x hx
    have hc : ContinuousAt (fun y : Fin d → ℝ => fun j => (y j : ℂ)) x := by
      exact continuousAt_pi.mpr fun j =>
        (Complex.continuous_ofReal.comp (continuous_apply j)).continuousAt
    exact ((h x hx).1 _ (Metric.mem_closedBall_self hρ.le)).continuousAt.comp
      (f := fun y : Fin d → ℝ => fun j => (y j : ℂ)) hc |>.congr (h x hx).2.2.symm
  · intro x hx
    rw [(h x hx).2.2.eq_of_nhds]
    exact (h x hx).2.1 _ (Metric.mem_closedBall_self hρ.le)
  · intro y i t ht
    let line : ℂ → Fin d → ℂ := fun z j => (y j : ℂ) + if j = i then z else 0
    have lreal (s : ℝ) : line s = fun j => ((y + Pi.single i s : Fin d → ℝ) j : ℂ) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [line]
      · simp [line, hj]
    have ld (z : ℂ) : DifferentiableAt ℂ line z := by
      apply differentiableAt_pi.mpr
      intro j
      by_cases hj : j = i
      · simp only [line, ite_eq_left hj]
        fun_prop
      · simp only [line, ite_eq_right hj]
        fun_prop
    have lm : Set.MapsTo line (Metric.closedBall (t : ℂ) ρ)
        (Metric.closedBall (fun j => ((y + Pi.single i t : Fin d → ℝ) j : ℂ)) ρ) := by
      rw [← lreal t]
      intro z hz
      apply (dist_pi_le_iff hρ.le).mpr
      intro j
      by_cases hj : j = i
      · simp only [line, ite_eq_left hj, dist_add_left]
        exact Metric.mem_closedBall.mp hz
      · simp [line, hj, hρ.le]
    let x : Fin d → ℝ := y + (Pi.single i t : Fin d → ℝ)
    obtain ⟨ha, hb, he⟩ := h x ht
    have hd : DifferentiableOn ℂ (G x ∘ line)
        (Metric.closedBall (t : ℂ) ρ) :=
      fun z hz => ((ha _ (lm hz)).differentiableAt.comp z (ld z)).differentiableWithinAt
    refine ⟨G x ∘ line, ?_, ?_, ?_⟩
    · exact ⟨hd.mono Metric.ball_subset_closedBall,
        hd.continuousOn.mono (closure_minimal Metric.ball_subset_closedBall
          Metric.isClosed_closedBall)⟩
    · intro z hz
      exact hb (line z) (lm (Metric.mem_closedBall.mpr (Metric.mem_sphere.mp hz).le))
    have hc : ContinuousAt (fun s : ℝ => (y + Pi.single i s : Fin d → ℝ)) t := by
      apply continuousAt_pi.mpr
      intro j
      by_cases hj : j = i
      · subst j
        simp only [Pi.add_apply, Pi.single_eq_same]
        fun_prop
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hj]
        fun_prop
    filter_upwards [hc.eventually he] with s hs
    simp only [Function.comp_apply, lreal]
    exact hs

end Q484.FourierCut
