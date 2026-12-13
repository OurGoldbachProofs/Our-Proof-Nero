import LebBase
open Real
namespace Leb
variable {n : ℕ}
theorem angle_bounds (j : Fin n) : angle n j ∈ Set.Ioo (0 : ℝ) π := by
  have jn : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  unfold angle
  refine ⟨by positivity, (div_lt_iff₀ hn).mpr ?_⟩
  rw [mul_comm π]
  exact mul_lt_mul_of_pos_right (by linarith) pi_pos

theorem angle_strictMono (n : ℕ) : StrictMono (angle n) := by
  intro i j hij
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
    (add_lt_add_left (Nat.cast_lt.mpr (show i.val < j.val from hij)) _) pi_pos) hn

theorem zeros_interior (n : ℕ) : Interior (zeros n) := by
  have ant : StrictAnti (zeros n) := by
    intro i j hij
    exact Real.strictAntiOn_cos (Set.Ioo_subset_Icc_self (angle_bounds i))
      (Set.Ioo_subset_Icc_self (angle_bounds j)) (angle_strictMono n hij)
  refine ⟨ant.injective,fun j => ?_⟩
  have h := angle_bounds j
  have H := Set.Ioo_subset_Icc_self h
  unfold zeros
  constructor
  · simpa using Real.strictAntiOn_cos H (Set.right_mem_Icc.mpr pi_pos.le) h.2
  · simpa using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr pi_pos.le) H h.1

theorem Interior.good {x : Fin n → ℝ} (hx : Interior x) : Good x :=
  ⟨hx.1,fun j => Set.Ioo_subset_Icc_self (hx.2 j)⟩

#print axioms zeros_interior
end Leb
