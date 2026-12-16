import Mathlib

namespace Q484.Upper

variable {F Ξ Y T : Type*} [NormedField F] [Fintype Y] [DecidableEq Y] [Fintype T]
    {B δ : ℝ}

private theorem polyStep {x y u v : F} {C : ℝ} {n : ℕ}
    (hB : 1 ≤ B) (hd : 0 ≤ δ) (hC : 0 ≤ C)
    (h : ‖x‖ ≤ B ∧ ‖y‖ ≤ B ∧ ‖x - y‖ ≤ δ)
    (hw : ‖u‖ ≤ C ∧ ‖u - v‖ ≤ (n : ℝ) * δ * C) :
    ‖x * u‖ ≤ B * C ∧ ‖x * u - y * v‖ ≤ ((n : ℝ) + 1) * δ * (B * C) := by
  have hb := zero_le_one.trans hB
  constructor
  · rw [norm_mul]
    exact mul_le_mul h.1 hw.1 (norm_nonneg _) hb
  rw [show x * u - y * v = (x - y) * u + y * (u - v) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine (add_le_add (mul_le_mul h.2.2 hw.1 (norm_nonneg _) hd)
    (mul_le_mul h.2.1 hw.2 (norm_nonneg _) hb)).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right hB (mul_nonneg hd hC)]

private theorem polySum (f : Y → F) {C : ℝ} (hc : 0 ≤ C) (h : ∀ y, ‖f y‖ ≤ C) :
    ‖∑ y, f y‖ ≤ max 1 (Fintype.card Y : ℝ) * C := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun y _ => h y)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hc

theorem polyWordNorm (A A' : Ξ → Matrix Y Y F) (L : List Ξ)
    (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (h : ∀ a ∈ L, ∀ i j, ‖A a i j‖ ≤ B ∧ ‖A' a i j‖ ≤ B ∧ ‖A a i j - A' a i j‖ ≤ δ)
    (i j : Y) :
    ‖(L.map A).prod i j‖ ≤ (max 1 (Fintype.card Y : ℝ) * B)^L.length ∧
    ‖(L.map A).prod i j - (L.map A').prod i j‖ ≤
      (L.length : ℝ) * δ * (max 1 (Fintype.card Y : ℝ) * B)^L.length := by
  have hb := zero_le_one.trans hB
  induction L generalizing i with
  | nil => by_cases hij : i = j <;> simp [hij]
  | cons a L ih =>
    have hs (k : Y) := polyStep (n := L.length) hB hδ
      (show 0 ≤ (max 1 (Fintype.card Y : ℝ) * B)^L.length by positivity)
      (h a (by simp) i k) (ih (fun b hmem => h b (List.mem_cons_of_mem _ hmem)) k)
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, List.length_cons,
      Nat.cast_add, Nat.cast_one, pow_succ']
    constructor
    · rw [mul_assoc]
      exact polySum _ (by positivity) (fun k => (hs k).1)
    · rw [← Finset.sum_sub_distrib]
      refine (polySum _ (C := ((L.length : ℝ) + 1) * δ *
        (B * (max 1 (Fintype.card Y : ℝ) * B)^L.length)) (by positivity)
        (fun k => (hs k).2)).trans_eq ?_
      ring

theorem polyTensorNorm (P P' : T → F) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (h : ∀ t, ‖P t‖ ≤ B ∧ ‖P' t‖ ≤ B ∧ ‖P t - P' t‖ ≤ δ) :
    ‖∏ t, P t‖ ≤ B^Fintype.card T ∧
    ‖(∏ t, P t) - ∏ t, P' t‖ ≤ (Fintype.card T : ℝ) * δ * B^Fintype.card T := by
  classical
  have hb := zero_le_one.trans hB
  have aux (s : Finset T) : ‖∏ t ∈ s, P t‖ ≤ B^s.card ∧
      ‖(∏ t ∈ s, P t) - ∏ t ∈ s, P' t‖ ≤ (s.card : ℝ) * δ * B^s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert t s ht ih =>
      rw [Finset.prod_insert ht, Finset.prod_insert ht, Finset.card_insert_of_notMem ht,
        Nat.cast_add, Nat.cast_one, pow_succ']
      exact polyStep hB hδ (pow_nonneg hb s.card) (h t) ih
  simpa only [Finset.card_univ] using aux Finset.univ

end Q484.Upper
