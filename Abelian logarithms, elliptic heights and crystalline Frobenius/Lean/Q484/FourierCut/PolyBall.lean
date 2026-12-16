import Q484.Arch.JointHeight
import Mathlib

namespace Q484.FourierCut

open MvPolynomial

/-- Polynomial evaluation preserves local analyticity and the degree bound
controls its norm on any set, in particular on a closed complex ball. -/
theorem polyBall {F σ : Type*} [Field F] {d D : ℕ} {W : ℝ}
    {s : Set (Fin d → ℂ)} (τ : F →+* ℂ) (q : MvPolynomial σ F)
    (z : (Fin d → ℂ) → σ → ℂ) (hd : q.totalDegree ≤ D) (hW : 1 ≤ W)
    (ha : ∀ i, AnalyticOnNhd ℂ (fun y => z y i) s)
    (hz : ∀ y ∈ s, ∀ i, ‖z y i‖ ≤ W) :
    AnalyticOnNhd ℂ (fun y => eval (z y) (MvPolynomial.map τ q)) s ∧
    ∀ y ∈ s, ‖eval (z y) (MvPolynomial.map τ q)‖ ≤
      (∑ e ∈ q.support, ‖τ (q.coeff e)‖) * W ^ D := by
  refine ⟨?_, fun y hy => Q484.Arch.mapped_eval_le τ q hd le_rfl hW (z y) (hz y hy)⟩
  intro x hx
  suffices ∀ p : MvPolynomial σ ℂ, AnalyticAt ℂ (fun y => eval (z y) p) x from
    this (MvPolynomial.map τ q)
  intro p
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact analyticAt_const
  | add p r hp hr =>
    simp only [map_add]
    exact hp.add hr
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (ha i x hx)

end Q484.FourierCut
