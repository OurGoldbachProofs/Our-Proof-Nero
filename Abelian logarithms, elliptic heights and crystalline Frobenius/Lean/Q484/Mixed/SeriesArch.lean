import Q484.Mixed.SeriesMonomial
import Q484.Smooth.SimplexMass

namespace Q484.Mixed
open Q484.Smooth MvPolynomial

private theorem sum_reverse_two (h : ℕ) :
    (∑ j ∈ Finset.range (h + 1), (2 : ℝ) ^ (h - j)) ≤ 2 ^ (h + 1) := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [pow_succ (2 : ℝ) (h + 1)]
    linarith

variable {α V F : Type*} [Field F]

theorem seriesProduct_arch (S : Finset α) (P : α → ℕ → MvPolynomial V F)
    (τ : F →+* ℂ) (C : α → ℝ) (D : ℝ) (hC : ∀ i ∈ S, 0 ≤ C i) (hD : 0 ≤ D)
    (hP : ∀ i ∈ S, ∀ j, simplexMass (MvPolynomial.map τ (P i j)) ≤ C i * D ^ j)
    (h : ℕ) :
    simplexMass (MvPolynomial.map τ (seriesProduct S P h)) ≤
      (∏ i ∈ S, C i) * D ^ h * 2 ^ (S.card + h) := by
  classical
  induction S using Finset.induction_on generalizing h with
  | empty =>
    rw [seriesProduct_empty]
    by_cases hz : h = 0
    · subst h
      simpa using (simplexMass_one (ι := V))
    · simp [hz, simplexMass]
      <;> positivity
  | @insert i S hi ih =>
    have hc : 0 ≤ C i := hC i (Finset.mem_insert_self _ _)
    have hcs : ∀ k ∈ S, 0 ≤ C k := fun k hk => hC k (Finset.mem_insert_of_mem hk)
    have hp := ih hcs (fun k hk => hP k (Finset.mem_insert_of_mem hk))
    have hcS : 0 ≤ ∏ k ∈ S, C k := Finset.prod_nonneg hcs
    rw [seriesProduct_insert S P hi, layerProduct, map_sum,
      Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine (simplexMass_sum _ _).trans ?_
    let B := C i * (∏ k ∈ S, C k) * D ^ h * 2 ^ S.card
    calc
      _ ≤ ∑ j ∈ Finset.range (h + 1), B * 2 ^ (h - j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [map_mul]
        refine (simplexMass_mul _ _).trans ?_
        refine (mul_le_mul (hP i (Finset.mem_insert_self _ _) j) (hp (h - j))
          (simplexMass_nonneg _) (by positivity)).trans_eq ?_
        have hj' : j ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        unfold B
        rw [pow_add]
        have hd : D ^ j * D ^ (h - j) = D ^ h := by
          rw [← pow_add, Nat.add_sub_of_le hj']
        rw [← hd]
        ring
      _ ≤ B * 2 ^ (h + 1) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_reverse_two h) (by unfold B; positivity)
      _ = _ := by
        rw [show S.card + 1 + h = S.card + (h + 1) by omega, pow_add (2 : ℝ) S.card]
        unfold B
        ring

theorem seriesProduct_arch_coeff (S : Finset α) (P : α → ℕ → MvPolynomial V F)
    (τ : F →+* ℂ) (C : α → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hP : ∀ i ∈ S, ∀ j, (∑ d ∈ (P i j).support, ‖τ ((P i j).coeff d)‖) ≤ C i * D ^ j)
    (h : ℕ) :
    (∑ d ∈ (seriesProduct S P h).support, ‖τ ((seriesProduct S P h).coeff d)‖) ≤
      (∏ i ∈ S, C i) * D ^ h * 2 ^ (S.card + h) := by
  have eq (p : MvPolynomial V F) :
      simplexMass (MvPolynomial.map τ p) = ∑ d ∈ p.support, ‖τ (p.coeff d)‖ := by
    unfold simplexMass
    rw [support_map_of_injective p τ.injective]
    simp only [coeff_map]
  have hb (i) (hi : i ∈ S) (j) : simplexMass (MvPolynomial.map τ (P i j)) ≤ C i * D ^ j :=
    (eq _).trans_le (hP i hi j)
  have hc (i) (hi : i ∈ S) : 0 ≤ C i := by
    simpa using (simplexMass_nonneg _).trans (hb i hi 0)
  rw [← eq]
  exact seriesProduct_arch S P τ C D hc hD hb h

theorem seriesMonomial_arch {I W K : Type} [Fintype I] [Field K]
    (d : I →₀ ℕ) (P : I → ℕ → MvPolynomial W K)
    (τ : K →+* ℂ) (C : ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hP : ∀ i j, (∑ e ∈ (P i j).support, ‖τ ((P i j).coeff e)‖) ≤ C * D ^ j)
    (h : ℕ) :
    (∑ e ∈ (seriesMonomial d P h).support, ‖τ ((seriesMonomial d P h).coeff e)‖) ≤
      C ^ d.degree * D ^ h * 2 ^ (d.degree + h) := by
  have ht := seriesProduct_arch_coeff Finset.univ (fun u : Σ i : I, Fin (d i) => P u.1)
    τ (fun _ => C) hD (fun u _ => hP u.1) h
  rw [Finset.prod_const, Finset.card_univ, seriesMonomial_card] at ht
  exact ht

end Q484.Mixed
