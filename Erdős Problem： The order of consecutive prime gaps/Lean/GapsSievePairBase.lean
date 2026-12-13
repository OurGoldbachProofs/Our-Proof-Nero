import GapsSieveBase
open Finset
namespace Gaps.Sieve
noncomputable section
variable {K : ℕ}
def pairCut (W N d : ℕ) : ℝ :=
  if d ≤ ⌊(N:ℝ)^(1/5:ℝ)⌋₊ then (mass W ⌊(N:ℝ)^(1/5:ℝ)⌋₊)⁻¹ else 0

def pairCoeff (W N : ℕ) (i j : Fin K) (d : Fin K → ℕ) : ℝ :=
  pairCut W N (d i) * pairCut W N (d j) *
  ∑ u ∈ support W N, ∑ v ∈ support W N,
    y N (Function.update (Function.update d i u) j v) * (u.totient:ℝ)⁻¹ * (v.totient:ℝ)⁻¹

def pairG (K N a : ℕ) : ℝ :=
  if a ≤ ⌊(N:ℝ)^(1/20:ℝ)⌋₊ then varG K (Real.log a / Real.log N) else 0

theorem pairG_nonneg (K N a : ℕ) : 0 ≤ pairG K N a := by
  have h : ∀ n : ℕ, 0 ≤ Real.log n := by
    intro n
    rcases n.eq_zero_or_pos with rfl|hn
    · simp
    exact Real.log_nonneg (by exact_mod_cast hn)
  have hn := h N
  have ha := h a
  have hk := varA_nonneg K
  unfold pairG varG
  split <;> positivity

theorem pairCut_nonneg (W N a : ℕ) : 0 ≤ pairCut W N a := by
  unfold pairCut mass
  split <;> positivity

theorem sum_pairG (K W N : ℕ) (hn : 1 < N) :
    (∑ d ∈ support W N, (d.totient:ℝ)⁻¹ * pairG K N d) =
      weightedMass W N (1/20) (varG K) := by
  have h : ⌊(N:ℝ)^(1/20:ℝ)⌋₊ ≤ N := by
    apply Nat.floor_le_of_le
    simpa using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ N by exact_mod_cast hn.le) (show (1/20:ℝ) ≤ 1 by norm_num)
  have he : (support W N).filter (fun a => a ≤ ⌊(N:ℝ)^(1/20:ℝ)⌋₊) =
      support W ⌊(N:ℝ)^(1/20:ℝ)⌋₊ := by
    ext d
    simp only [support,mem_filter,mem_Icc]
    grind
  simp only [pairG,mul_ite,mul_zero,← sum_filter,he,weightedMass]
end
end Gaps.Sieve
