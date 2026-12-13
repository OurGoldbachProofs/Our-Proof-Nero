import Mathlib
open Filter Topology
namespace Gaps.Sieve

theorem var_limit {a b : ℕ → ℝ} {U : ℕ → ℕ → ℕ → ℝ}
    {B : ℕ → ℕ → ℝ} {l ε : ℝ}
    (h : Tendsto (fun k => a k * b k) atTop (𝓝 l))
    (bound : ∀ k, ∀ C δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0 < W →
      (W:ℝ) ≤ (N:ℝ)^C → |(B W N)⁻¹ * U k W N - b k| ≤ δ)
    (pos : ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0 < W → 0 < B W N)
    (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0 < W → (W:ℝ) ≤ (N:ℝ)^C →
    (l - ε)*B W N ≤ a k*U k W N ∧ a k*U k W N ≤ (l + ε)*B W N := by
  filter_upwards [Metric.tendsto_nhds.mp h (ε/2) (by positivity)] with k hk
  rw [Real.dist_eq] at hk
  intro C
  filter_upwards [pos, bound k C (ε/2/(|a k|+1)) (by positivity)] with N hN hb
  intro W hw hw'
  have p := hN W hw
  have h₁ := hb W hw hw'
  have h₂ : |a k * ((B W N)⁻¹ * U k W N - b k)| ≤ ε/2 := by
    rw [abs_mul]
    calc
      _ ≤ (|a k|+1) * (ε/2/(|a k|+1)) := by gcongr; linarith
      _ = _ := by field_simp
  have h₃ := abs_le.mp h₂
  have h₄ := abs_lt.mp hk
  constructor
  · rw [← le_div_iff₀ p, div_eq_mul_inv]
    linarith
  · rw [← div_le_iff₀ p, div_eq_mul_inv]
    linarith

#print axioms var_limit
end Gaps.Sieve
