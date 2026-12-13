import GapsAppCyclic
import GapsAppGrowth
import GapsAppPeriod
open Filter Topology
namespace GapsApp

theorem strengthened_lower {D : ℕ → ℕ} {k : ℕ} (hk : 0 < k)
    (g : Growth D) (hd : ∀ᶠ n in atTop, good D k n) :
    k ≤ (recurrent D k).ncard := by
  by_contra! hs
  obtain ⟨p,hp,h⟩ := period hk hd hs
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have bound (n : ℕ) : n ≤ p * D n + N + p := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < N + p
      · omega
      have lt := hN (n-p) (by omega)
      rw [Nat.sub_add_cancel (by omega : p ≤ n)] at lt
      have le := Nat.mul_le_mul_left p (Nat.succ_le_of_lt lt)
      rw [Nat.mul_succ] at le
      have prev := ih (n-p) (by omega)
      omega
  obtain ⟨_,a,step,ha⟩ := g
  refine no_linear step ha (show (0 : ℝ) < 1 / (2 * p : ℝ) by positivity) ?_
  filter_upwards [eventually_ge_atTop (2 * (N + p))] with n hn
  have est : n ≤ 2 * (p * D n) := by have := bound n; omega
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity : 0 < (2 * p : ℝ)), mul_comm, mul_assoc]
  exact_mod_cast est
#print axioms strengthened_lower
end GapsApp
