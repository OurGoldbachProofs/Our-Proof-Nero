import Mathlib
open Filter
namespace SymReturns
noncomputable section
local notation "𝕋" => AddCircle (1 : ℝ)

private def rep (x : 𝕋) : ℝ := (AddCircle.equivIco 1 0 x).val

private def cell (N : ℕ) (h : 0 < N) (x : 𝕋) : Fin N :=
  ⟨⌊rep x * N⌋₊, by
    have a : rep x < 1 := by simpa [rep] using (AddCircle.equivIco 1 0 x).property.2
    apply (Nat.floor_lt (mul_nonneg (show 0 ≤ rep x from
      (AddCircle.equivIco 1 0 x).property.1) (Nat.cast_nonneg _))).mpr
    simpa using mul_lt_mul_of_pos_right a (Nat.cast_pos (α := ℝ) |>.mpr h)⟩

private theorem small {N : ℕ} (h : 0 < N) (x y : 𝕋) (eq : cell N h x = cell N h y) :
    ‖x - y‖ ≤ 1 / (N : ℝ) := by
  have aux (z : 𝕋) : ((cell N h z).val : ℝ) ≤ rep z * N ∧
      rep z * N < ((cell N h z).val : ℝ) + 1 :=
    ⟨Nat.floor_le (mul_nonneg (show 0 ≤ rep z from
      (AddCircle.equivIco 1 0 z).property.1) (Nat.cast_nonneg _)), Nat.lt_floor_add_one _⟩
  have ax := aux x
  rw [eq] at ax
  have ay := aux y
  have b : |rep x - rep y| ≤ 1 / (N : ℝ) := by
    rw [abs_le]
    constructor
    · rw [neg_le,le_div_iff₀ (by positivity : (0:ℝ) < N)]
      linarith
    · rw [le_div_iff₀ (by positivity : (0:ℝ) < N)]
      linarith
  have e : ((rep x - rep y : ℝ) : 𝕋) = x - y := by
    rw [AddCircle.coe_sub]
    exact congrArg₂ (· - ·) (AddCircle.coe_equivIco (a := 0)) (AddCircle.coe_equivIco (a := 0))
  rw [← e]
  apply le_trans _ b
  rcases le_total |rep x - rep y| (|(1:ℝ)| / 2) with l|l
  · exact ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr l).le
  exact (AddCircle.norm_le_half_period 1 one_ne_zero).trans l

private theorem approx (d N : ℕ) (hN : 0 < N) (α : Fin d → 𝕋) :
    ∃ h : ℕ, 0 < h ∧ h ≤ N^d ∧ ‖h • α‖ ≤ 1 / (N:ℝ) := by
  let c : Fin (N^d+1) → Fin d → Fin N := fun n i => cell N hN (n.val • α i)
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
  have step : ∀ a b : Fin (N^d+1), a < b → c a = c b →
      ∃ h : ℕ, 0 < h ∧ h ≤ N^d ∧ ‖h • α‖ ≤ 1 / (N:ℝ) := by
    intro i j lt e
    refine ⟨j.val - i.val, Nat.sub_pos_of_lt lt, Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt_succ j.isLt), ?_⟩
    have eq' : (j.val - i.val) • α = j.val • α - i.val • α := by
      rw [eq_sub_iff_add_eq,← add_smul,Nat.sub_add_cancel (show i.val ≤ j.val from lt.le)]
    rw [eq', pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    exact small hN _ _ (congrFun e.symm k)
  exact (lt_or_gt_of_ne ne).elim (fun l => step a b l eq) (fun l => step b a l eq.symm)

theorem torus (d L : ℕ) (α : Fin d → 𝕋) :
    ∃ D : ℕ, 0 < D ∧ ∀ q : ℕ, ∀ᶠ s : ℕ in Filter.atTop, ∃ h : ℕ, 0 < h ∧
      h ≤ 2^(s*D) ∧ ∀ j : ℕ, j < q → dist ((j*h) • α) 0 < ((2:ℝ)⁻¹)^((s+1)*L) := by
  refine ⟨(2*L+1)*d+1,by omega,?_⟩
  intro q
  filter_upwards [eventually_ge_atTop (q+1)] with s hs
  obtain ⟨h,hp,hle,hsmall⟩ := approx d (2^(s*(2*L+1))) (by positivity) α
  refine ⟨h,hp,hle.trans ?_,?_⟩
  · rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.mul_add s ((2*L+1)*d) 1,← Nat.mul_assoc]
    omega
  intro j hj
  rw [dist_zero_right,mul_smul]
  apply lt_of_le_of_lt norm_nsmul_le
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _))
  push_cast
  rw [inv_pow,← one_div,mul_one_div,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  have js : (j:ℝ) < 2^s := by
    exact_mod_cast (show j < 2^s by have := Nat.lt_two_pow_self (n := s); omega)
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right js (by positivity))
  rw [← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith
#print axioms torus
end
end SymReturns
