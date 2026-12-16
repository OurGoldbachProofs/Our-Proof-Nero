import Q484.Compression.ChainOutput
import Q484.Compression.Model

namespace Q484.TraceNext
open Q484.Compression

set_option maxHeartbeats 1000000

private theorem stationWord {L X : Type} [Fintype X] [DecidableEq X]
    (V : L → Matrix X X ℂ) (B : ℝ) (hB : 0 ≤ B) (hd : (Fintype.card X : ℝ) ≤ B)
    (hv : ∀ l i j, ‖V l i j‖ ≤ B) (w : List L) :
    ∀ i j, ‖(w.map V).prod i j‖ ≤ B^(2*w.length) := by
  induction w with
  | nil =>
    intro i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  | cons l w ih =>
    intro i j
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply, List.length_cons]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _x : X, B * B^(2*w.length) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [norm_mul]
        exact mul_le_mul (hv l i x) (ih x j) (norm_nonneg _) hB
      _ = (Fintype.card X : ℝ) * (B * B^(2*w.length)) := by simp
      _ ≤ B * (B * B^(2*w.length)) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = _ := by rw [Nat.mul_succ, pow_add]; ring

/-- Section 2.3. Entrywise bound for a finite linear combination of words,
including the empty word and the additive correction. -/
theorem stationBound {L X : Type} [Fintype X] [DecidableEq X]
    (V : L → Matrix X X ℂ) (terms : List (ℂ × List L)) (corr : Matrix X X ℂ)
    (B : ℝ) (k : ℕ) (hB : 2 ≤ B) (hd : (Fintype.card X : ℝ) ≤ B)
    (ht : (terms.length : ℝ) ≤ B) (hlen : ∀ t ∈ terms, t.2.length ≤ k)
    (hw : ∀ t ∈ terms, ‖t.1‖ ≤ B) (hv : ∀ l i j, ‖V l i j‖ ≤ B)
    (hc : ∀ i j, ‖corr i j‖ ≤ B) :
    ∀ i j, ‖(station V terms + corr) i j‖ ≤ B^(2*k+4) := by
  have h1 : 1 ≤ B := by linarith
  have h0 := zero_le_one.trans h1
  intro i j
  have hs : ‖station V terms i j‖ ≤ terms.length * (B * B^(2*k)) := by
    clear ht
    unfold station
    induction terms with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, List.length_cons, Nat.cast_succ]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, add_mul, one_mul, add_comm ((ts.length : ℝ) * _)]
      exact add_le_add (mul_le_mul (hw t (by simp))
        ((stationWord V B h0 hd hv t.2 i j).trans
          (pow_le_pow_right₀ h1 (Nat.mul_le_mul_left 2 (hlen t (by simp)))))
        (norm_nonneg _) h0)
        (ih (fun s hs => hlen s (List.mem_cons_of_mem _ hs))
          (fun s hs => hw s (List.mem_cons_of_mem _ hs)))
  have hs' : ‖station V terms i j‖ ≤ B^(2*k+2) := by
    refine hs.trans ((mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq ?_)
    rw [pow_add]; ring
  have hc' : ‖corr i j‖ ≤ B^(2*k+2) := by
    exact (hc i j).trans (by simpa using (pow_le_pow_right₀ h1 (show 1 ≤ 2*k+2 by omega)))
  rw [Matrix.add_apply]
  refine (norm_add_le _ _).trans ((add_le_add hs' hc').trans ?_)
  rw [← two_mul]
  calc
    _ ≤ B * B^(2*k+2) := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = B^(2*k+2+1) := (pow_succ' B _).symm
    _ ≤ _ := pow_le_pow_right₀ h1 (by omega)

/-- Section 2.3. The same polynomial budget covers the telescoping error
when the word length plus one also fits inside the base. -/
theorem stationCostBound {L X : Type} [Fintype X]
    (terms : List (ℂ × List L)) (B : ℝ) (k : ℕ)
    (hB : 2 ≤ B) (hd : (Fintype.card X : ℝ) ≤ B) (ht : (terms.length : ℝ) ≤ B)
    (hlen : ∀ t ∈ terms, t.2.length ≤ k) (hw : ∀ t ∈ terms, ‖t.1‖ ≤ B)
    (hk : (k : ℝ) + 1 ≤ B) :
    stationCost (Fintype.card X) B terms ≤ B^(2*k+4) := by
  have h1 : 1 ≤ B := by linarith
  have h0 := zero_le_one.trans h1
  have hs : stationCost (Fintype.card X) B terms ≤
      terms.length * (B * (B^k * B * B^k)) := by
    clear ht
    unfold stationCost
    induction terms with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [Nat.cast_succ ts.length, add_mul, one_mul, add_comm ((ts.length : ℝ) * _)]
      have htk := hlen t (by simp)
      have hp := pow_le_pow_right₀ h1 htk
      have hn := (pow_le_pow_left₀ (Nat.cast_nonneg _) hd t.2.length).trans hp
      have hl : ((t.2.length + 1 : ℕ) : ℝ) ≤ B := by
        rw [Nat.cast_succ]
        exact (add_le_add (Nat.cast_le.mpr htk) (le_refl (1 : ℝ))).trans hk
      exact add_le_add (mul_le_mul (hw t (by simp))
        (mul_le_mul (mul_le_mul hn hl (by positivity) (by positivity)) hp
          (by positivity) (by positivity)) (by positivity) h0)
        (ih (fun s hs => hlen s (List.mem_cons_of_mem _ hs))
          (fun s hs => hw s (List.mem_cons_of_mem _ hs)))
  refine hs.trans ((mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_)
  calc
    _ = B^(2*k+3) := by rw [pow_add, Nat.mul_comm 2 k, pow_mul]; ring
    _ ≤ _ := pow_le_pow_right₀ h1 (by omega)

end Q484.TraceNext
