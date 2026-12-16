import Q484.MovingCompare.JetShiftWord

namespace Q484.MovingCompare
open Q484.Tensor Q484.Compression Q484.Smooth

variable {X H A I Ξ : Type} [Fintype X] [DecidableEq X]
    [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] {m s : ℕ}

theorem shiftStreamGrid (i : Matrix ((H × A) × I) X ℂ)
    (p : Matrix X ((H × A) × I) ℂ)
    (V core : Ξ → Matrix X X ℂ) (M : Ξ → A → Matrix H H ℂ) (cost loss : Ξ → ℕ)
    (x : ℝ) (digits : Fin (m*s) × Bool → ℤ → List Ξ)
    (stream : ∀ w : List Ξ, (i * (w.map V).prod * p -
      repeatedBlock I (Matrix.blockDiagonal (fun b => (w.map fun a => M a b).prod))).rank ≤
      (if w.isEmpty then Fintype.card ((H × A) × I) - Fintype.card X else 0) +
      (w.map cost).sum)
    (h : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∀ a ∈ digits t z,
      (core a - V a).rank ≤ loss a) :
    ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → ∀ a ∈ digits t z,
      (i * core a * p - repeatedBlock I (Matrix.blockDiagonal (M a))).rank ≤
        loss a + cost a := by
  intro t z hz a ha
  have h₁ : (i * (core a - V a) * p).rank ≤ loss a :=
    (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_right _ _).trans (h t z hz a ha))
  have h₂ : (i * V a * p - repeatedBlock I (Matrix.blockDiagonal (M a))).rank ≤ cost a := by
    simpa using stream [a]
  rw [Matrix.mul_sub, Matrix.sub_mul] at h₁
  have ht := (rankSumBound _ _).trans (Nat.add_le_add h₁ h₂)
  rwa [sub_add_sub_cancel] at ht

theorem shiftSumCost (w : List Ξ) (cost : Ξ → ℕ) {n b : ℕ}
    (hlen : w.length ≤ n) (hb : ∀ a ∈ w, cost a ≤ b) :
    (w.map cost).sum ≤ n * b := by
  refine le_trans ?_ (Nat.mul_le_mul_right b hlen)
  clear hlen
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih (fun z hz => hb z (List.mem_cons_of_mem _ hz))) (hb a (by simp))

theorem shiftGridCost (w : List Ξ) (cost : Ξ → ℕ) {extra n b : ℕ}
    (hne : w ≠ []) (hlen : w.length ≤ n) (hb : ∀ a ∈ w, cost a ≤ b) :
    (if w.isEmpty then extra else 0) + (w.map cost).sum ≤ n * b := by
  have h : w.isEmpty = false := by cases w <;> simp_all
  simpa only [h, Bool.false_eq_true, ↓reduceIte, zero_add] using shiftSumCost w cost hlen hb

end Q484.MovingCompare
