import MultDefs
open Set MeasureTheory
namespace Multiples
set_option maxHeartbeats 2400000
private theorem ordered {S : Set ℝ}
    (h : ∀ x : ℝ, 1 < x → ∀ m n : ℕ, 0 < n → n < m →
      (m:ℝ)*x ∈ S → (n:ℝ)*x ∈ S → False) : Admissible S := by
  intro x hx m n hm hn hmx hnx
  rcases lt_trichotomy m n with lt|eq|gt
  · exact (h x hx n m hm lt hnx hmx).elim
  · exact eq
  · exact (h x hx m n hn gt hmx hnx).elim

theorem first_no {T : ℝ} (ht : T ≤ 5) : Admissible (firstExchange T) := by
  apply ordered
  intro x hx m n hn lt hmx hnx
  simp only [firstExchange, mem_union, mem_sdiff, mem_Ioo] at hmx hnx
  have hm : m ≤ 4 := by
    by_contra! h
    have g : (5:ℝ) ≤ m := by exact_mod_cast h
    rcases hmx with h|h <;> nlinarith [show (m:ℝ)*x > 5 by nlinarith]
  have low : 2 ≤ m := by omega
  interval_cases m <;> interval_cases n <;> norm_num at hmx hnx <;>
    grind

theorem base_admissible : Admissible baseSet := by
  apply ordered
  intro x hx m n hn lt hmx hnx
  simp only [baseSet, mem_union, mem_Ioo] at hmx hnx
  have hm : m ≤ 4 := by
    by_contra! h
    have g : (5:ℝ) ≤ m := by exact_mod_cast h
    have hh : (m:ℝ)*x > 5 := by nlinarith
    grind
  have low : 2 ≤ m := by omega
  interval_cases m <;> interval_cases n <;> norm_num at hmx hnx <;> grind

theorem exchange_admissible (T : ℝ) : Admissible (exchange T) := by
  apply ordered
  intro x hx m n hn lt hmx hnx
  have sl : (n:ℝ)*x < (m:ℝ)*x := mul_lt_mul_of_pos_right (by exact_mod_cast lt) (by linarith)
  have upper := min_le_right T (27/4)
  rcases hmx with h|h
  · rcases hnx with h'|h'
    · exact (Nat.ne_of_lt lt) (base_admissible x hx n m hn (by omega) h'.1 h.1)
    · have hb := h.1
      simp only [baseSet, mem_union, mem_Ioo] at hb
      have lower : 20/3 < (n:ℝ)*x := h'.1
      grind
  · change 20/3 < (m:ℝ)*x ∧ (m:ℝ)*x < min T (27/4) at h
    have hm : m ≤ 6 := by
      by_contra! g
      have ll : (7:ℝ) ≤ m := by exact_mod_cast g
      nlinarith [h.2]
    have low : 2 ≤ m := by omega
    simp only [exchange, baseSet, interval, mem_union, mem_sdiff, mem_Ioo] at hnx
    interval_cases m <;> interval_cases n <;> norm_num at h hnx <;> grind

#print axioms exchange_admissible
end Multiples
