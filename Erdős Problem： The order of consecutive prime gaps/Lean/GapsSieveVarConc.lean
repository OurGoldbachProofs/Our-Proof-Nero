import Mathlib
open Finset
namespace Gaps.Sieve

private theorem centered_pair (s : Finset ℕ) (u v : ℕ → ℝ)
    (hu : ∑ x ∈ s, u x = 1) (hv : ∑ x ∈ s, u x * v x = 0)
    {n : ℕ} (i j : Fin n) :
    (∑ x ∈ Fintype.piFinset (fun _ : Fin n => s),
      (∏ k, u (x k)) * (v (x i) * v (x j))) =
      if i = j then ∑ a ∈ s, u a * v a ^ 2 else 0 := by
  calc
    _ = ∑ x ∈ Fintype.piFinset (fun _ : Fin n => s),
        ∏ k, u (x k) * (if k = i then v (x k) else 1) *
          (if k = j then v (x k) else 1) := by
      apply sum_congr rfl
      intro x _
      simp only [prod_mul_distrib, Fintype.prod_ite_eq', mul_assoc]
    _ = _ := by
      rw [sum_prod_piFinset s (fun k a => u a * (if k = i then v a else 1) *
        (if k = j then v a else 1))]
      split_ifs with hij
      · subst j
        rw [prod_eq_single_of_mem i (mem_univ _)]
        · simp [sq, mul_assoc]
        · intro k _ hk
          simp [hk, hu]
      · apply prod_eq_zero (mem_univ i)
        simp [hij, hv]

private theorem centered_sum (s : Finset ℕ) (u v : ℕ → ℝ)
    (hu : ∑ x ∈ s, u x = 1) (hv : ∑ x ∈ s, u x * v x = 0)
    (n : ℕ) :
    (∑ x ∈ Fintype.piFinset (fun _ : Fin n => s),
      (∏ k, u (x k)) * (∑ i, v (x i)) ^ 2) =
      n * (∑ a ∈ s, u a * v a ^ 2) := by
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n,
        ∑ x ∈ Fintype.piFinset (fun _ : Fin n => s),
        (∏ k, u (x k)) * (v (x i) * v (x j)) := by
      simp_rw [sq, sum_mul_sum, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := by simp [centered_pair s u v hu hv]

private theorem normalized (s : Finset ℕ) (u t : ℕ → ℝ) (n : ℕ)
    (hw : ∀ x ∈ s, 0 ≤ u x) (hu : ∑ x ∈ s, u x = 1)
    (hm : (n : ℝ) * (∑ x ∈ s, u x * t x) ≤ 1/60)
    (hv : (n : ℝ) * (∑ x ∈ s, u x * (t x)^2) ≤ 1/2000000) :
    (99/100 : ℝ) ≤ ∑ x ∈ Fintype.piFinset (fun _ : Fin n => s),
      if ∑ i, t (x i) ≤ 1/40 then ∏ i, u (x i) else 0 := by
  let μ := ∑ x ∈ s, u x * t x
  have hz : ∑ a ∈ s, u a * (t a - μ) = 0 := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hu]
    simp [μ]
  have bound : ∑ a ∈ s, u a * (t a - μ)^2 ≤ ∑ a ∈ s, u a * t a ^ 2 := by
    have eq : (∑ a ∈ s, u a * (t a - μ)^2) =
        (∑ a ∈ s, u a * t a ^ 2) - (∑ a ∈ s, u a * t a) * (2 * μ)
        + (∑ a ∈ s, u a) * μ^2 := by
      rw [sum_mul, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl (fun _ _ => by ring)
    rw [eq,hu]
    change _ - μ * (2 * μ) + _ ≤ _
    nlinarith [sq_nonneg μ]
  have hbound := (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) n)).trans hv
  rw [← centered_sum s u (fun a => t a - μ) hu hz n] at hbound
  have mass := sum_pow' s u n
  rw [hu,one_pow] at mass
  have h : (∑ x ∈ Fintype.piFinset (fun _ : Fin n => s), ∏ i, u (x i)) ≤
      (∑ x ∈ Fintype.piFinset (fun _ : Fin n => s),
        if ∑ i, t (x i) ≤ 1/40 then ∏ i, u (x i) else 0) +
      14400 * (∑ x ∈ Fintype.piFinset (fun _ : Fin n => s),
        (∏ i, u (x i)) * (∑ i, (t (x i) - μ)) ^ 2) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have hp : 0 ≤ ∏ i, u (x i) := prod_nonneg (fun i _ => hw _ (Fintype.mem_piFinset.mp hx i))
    split_ifs with hcut
    · exact le_add_of_nonneg_right (by positivity)
    · rw [zero_add, ← mul_assoc, mul_comm (14400 : ℝ), mul_assoc]
      apply le_mul_of_one_le_right hp
      have hd : 1/120 ≤ ∑ i, (t (x i) - μ) := by
        rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        change (n : ℝ) * μ ≤ _ at hm
        linarith
      nlinarith [sq_nonneg ((∑ i, (t (x i) - μ)) - 1/120)]
  linarith only [mass, h, hbound]

theorem concentration (s : Finset ℕ) (w t : ℕ → ℝ) (n : ℕ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hp : 0 < ∑ x ∈ s, w x)
    (hm : (n:ℝ) * (∑ x ∈ s, w x * t x) ≤ (1/60) * (∑ x ∈ s, w x))
    (hv : (n:ℝ) * (∑ x ∈ s, w x * (t x)^2) ≤ (1/2000000) * (∑ x ∈ s, w x)) :
    (99/100:ℝ) * (∑ x ∈ s, w x)^n ≤ ∑ x ∈ Fintype.piFinset (fun _ : Fin n => s),
      if ∑ i, t (x i) ≤ 1/40 then ∏ i, w (x i) else 0 := by
  let u := fun a => w a / (∑ x ∈ s, w x)
  have hu : ∑ x ∈ s, u x = 1 := by
    simp only [u, div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ hp.ne']
  have h : ∀ (f : ℕ → ℝ) (r : ℝ), (n:ℝ) * (∑ x ∈ s, w x * f x) ≤ r * (∑ x ∈ s, w x) →
      (n:ℝ) * (∑ x ∈ s, u x * f x) ≤ r := by
    intro f r h
    simp only [u, div_mul_eq_mul_div, ← sum_div, ← mul_div_assoc]
    exact (div_le_iff₀ hp).mpr h
  have hh := normalized s u t n (fun x hx => div_nonneg (hw _ hx) hp.le) hu
    (h t _ hm) (h (fun a => t a ^ 2) _ hv)
  refine (le_div_iff₀ (pow_pos hp n)).mp ?_
  rw [sum_div]
  apply hh.trans
  apply sum_le_sum
  intro x _
  split_ifs <;> simp [u, prod_div_distrib]
#print axioms concentration
end Gaps.Sieve
