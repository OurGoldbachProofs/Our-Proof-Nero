import Mathlib
open Finset
namespace Gaps
noncomputable section

def diffWeight (P : Finset ℕ) (C : ℝ) (d : ℕ) : ℝ :=
  ∏ p ∈ P, if p ∣ d then 1 + C / (p : ℝ) else 1

theorem diffWeight_nonneg (P : Finset ℕ) {C : ℝ} (hC : 0 ≤ C) (d : ℕ) :
    0 ≤ diffWeight P C d := by
  unfold diffWeight
  exact prod_nonneg fun i _ => by split <;> positivity

private theorem sum_insert_prime {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (hn : p ∉ P)
    (hP : ∀ q ∈ P, Nat.Prime q) (C : ℝ) (y : ℕ) :
    ∑ d ∈ Icc 1 y, diffWeight (insert p P) C d =
      (∑ d ∈ Icc 1 y, diffWeight P C d) +
        (C / p) * ∑ d ∈ Icc 1 (y / p), diffWeight P C d := by
  have hi : (Icc 1 y).filter (p ∣ ·) = (Icc 1 (y / p)).image (· * p) := by
    ext d
    simp only [mem_filter, mem_Icc, mem_image, Nat.le_div_iff_mul_le hp.pos]
    constructor
    · rintro ⟨⟨hd,hy⟩,⟨n,rfl⟩⟩
      refine ⟨n,⟨?_,by rwa [mul_comm]⟩,mul_comm _ _⟩
      by_contra! h
      have : n = 0 := by omega
      simp [this] at hd
    · rintro ⟨n,⟨hn',hy⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos hn' hp.pos,hy⟩,dvd_mul_left _ _⟩
  have he : ∑ d ∈ (Icc 1 y).filter (p ∣ ·), diffWeight P C d =
      ∑ d ∈ Icc 1 (y / p), diffWeight P C d := by
    rw [hi,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hp.pos h)]
    apply sum_congr rfl
    intro n _
    apply prod_congr rfl
    intro q hq
    have h : ¬ q ∣ p := fun v => hn (((Nat.prime_dvd_prime_iff_eq (hP q hq) hp).mp v) ▸ hq)
    simp [(hP q hq).dvd_mul,h]
  rw [← he,sum_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  unfold diffWeight
  rw [prod_insert hn]
  split <;> ring

private theorem partial_bound {C : ℝ} (hC : 0 ≤ C) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (y : ℕ) :
    ∑ d ∈ Icc 1 y, diffWeight P C d ≤
      Real.exp (∑ p ∈ P, C * (1 / (p:ℝ)^2)) * y := by
  induction P using Finset.induction_on generalizing y with
  | empty => simp [diffWeight,Nat.card_Icc]
  | @insert p P hn ih =>
    have hp := hP p (mem_insert_self _ _)
    have hq := fun q (h : q ∈ P) => hP q (mem_insert_of_mem h)
    have pos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hy : ((y / p : ℕ) : ℝ) ≤ (y:ℝ) / p := by
      apply (le_div_iff₀ pos).mpr
      exact_mod_cast Nat.div_mul_le_self y p
    rw [sum_insert_prime hp hn hq,sum_insert hn,Real.exp_add]
    let E := Real.exp (∑ q ∈ P, C * (1 / (q:ℝ)^2))
    have hE : 0 ≤ E := (Real.exp_pos _).le
    refine (add_le_add (ih hq y) (mul_le_mul_of_nonneg_left
      ((ih hq (y/p)).trans (mul_le_mul_of_nonneg_left hy hE)) (by positivity))).trans ?_
    calc
      E * y + C / p * (E * ((y:ℝ)/p)) =
          (C * (1 / (p:ℝ)^2) + 1) * E * y := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.add_one_le_exp _) hE) (by positivity)

theorem diffWeight_bound {C : ℝ} (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) → ∀ y : ℕ,
      ∑ d ∈ Finset.Icc 1 y, diffWeight P C d ≤ B * y := by
  have hs : Summable (fun p : ℕ => C * (1 / (p:ℝ)^2)) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).mul_left C
  refine ⟨Real.exp (∑' p : ℕ, C * (1 / (p:ℝ)^2)), Real.exp_pos _, ?_⟩
  intro P hP y
  exact (partial_bound hC P hP y).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (hs.sum_le_tsum P (fun _ _ => by positivity))) (by positivity))

#print axioms diffWeight_bound
end
end Gaps
