import Mathlib

namespace Q484.Crystal

variable {I : Type*} [DecidableEq I]

def tracePoleIndex (i₀ i : I) (j : Option I) : ℤ :=
  match j with
  | none => if i = i₀ then -3 else 0
  | some k => if i = k then -2 else 0

theorem trace_order_index (i₀ : I) (x : Option I → ℤ) (s : Finset (Option I))
    (hs : s.Nonempty) (n : ℤ) (hn : 2 ≤ n) :
    ∃ i : I, ∃ j ∈ s, tracePoleIndex i₀ i j < 0 ∧
      ∀ k ∈ s, k ≠ j →
        n * x j + tracePoleIndex i₀ i j < n * x k + tracePoleIndex i₀ i k := by
  obtain ⟨j,hj,hmin⟩ := s.exists_min_image x hs
  by_cases h : none ∈ s ∧ x none ≤ x j
  · refine ⟨i₀,none,h.1,by simp [tracePoleIndex],?_⟩
    intro k hk hne
    have le := mul_le_mul_of_nonneg_left (h.2.trans (hmin k hk)) (by omega : 0 ≤ n)
    cases k with
    | none => exact (hne rfl).elim
    | some a =>
      have h₀ : tracePoleIndex i₀ i₀ none = -3 := by simp [tracePoleIndex]
      have ha : -2 ≤ tracePoleIndex i₀ i₀ (some a) := by
        simp only [tracePoleIndex]
        split <;> omega
      omega
  cases j with
  | none => exact (h ⟨hj,le_rfl⟩).elim
  | some i =>
    refine ⟨i,some i,hj,by simp [tracePoleIndex],?_⟩
    intro k hk hne
    have le := mul_le_mul_of_nonneg_left (hmin k hk) (by omega : 0 ≤ n)
    cases k with
    | none =>
      have lt : x (some i) < x none := lt_of_not_ge (fun e => h ⟨hk,e⟩)
      have gap := mul_le_mul_of_nonneg_left (show x (some i) + 1 ≤ x none by omega)
        (by omega : 0 ≤ n)
      rw [mul_add,mul_one] at gap
      have hi : tracePoleIndex i₀ i (some i) = -2 := by simp [tracePoleIndex]
      have h₀ : -3 ≤ tracePoleIndex i₀ i none := by
        simp only [tracePoleIndex]
        split <;> omega
      omega
    | some a =>
      have ne : i ≠ a := fun e => hne (congrArg some e.symm)
      have hi : tracePoleIndex i₀ i (some i) = -2 := by simp [tracePoleIndex]
      have ha : tracePoleIndex i₀ i (some a) = 0 := by simp [tracePoleIndex, ne]
      omega

end Q484.Crystal
