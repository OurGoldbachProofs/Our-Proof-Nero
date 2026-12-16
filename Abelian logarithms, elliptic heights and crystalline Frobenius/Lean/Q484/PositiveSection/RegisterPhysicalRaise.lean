import Q484.MovingCompare.WordSize

namespace Q484.PositiveSection
open Q484.MovingCompare

variable {K X Ξ : Type} [Field K] [NumberField K] [Fintype X] [DecidableEq X]
    {n l : ℕ} {x R : ℝ} {Z : Ξ → Matrix X X K}
    {digits : Fin (n*l) × Bool → ℤ → List Ξ}

theorem registerWordRaise {w w' : ℝ} (hw : w ≤ w')
    (h : Nonempty (WordSize (n := n) (l := l) x Z digits w ((2 : ℝ)^w))) :
    Nonempty (WordSize (n := n) (l := l) x Z digits w' ((2 : ℝ)^w')) := by
  obtain ⟨v⟩ := h
  exact ⟨⟨v.J, v.hJ, v.length, v.size, v.hsize, v.hlen, v.hden, v.hall,
    v.hB.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hw),
    v.hJlog.trans (mul_le_mul_of_nonneg_right hw (Real.log_nonneg (by norm_num)))⟩⟩

theorem registerWordRaiseAt (m a b : ℕ) (hR : 1 ≤ R) (hab : a ≤ b)
    (h : Nonempty (WordSize (n := n) (l := l) x Z digits
      ((m : ℝ)*R^((a+135 : ℕ) : ℝ)) ((2 : ℝ)^((m : ℝ)*R^((a+135 : ℕ) : ℝ))))) :
    Nonempty (WordSize (n := n) (l := l) x Z digits
      ((m : ℝ)*R^((b+135 : ℕ) : ℝ)) ((2 : ℝ)^((m : ℝ)*R^((b+135 : ℕ) : ℝ)))) := by
  refine registerWordRaise (n := n) (l := l) ?_ h
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR
    (Nat.cast_le.mpr (Nat.add_le_add_right hab 135))) (Nat.cast_nonneg m)

theorem registerPhysicalRaise (m a b k cc : ℕ) (hR : 1 ≤ R) (hab : a ≤ b)
    (A : Ξ → Matrix X X K)
    (h : ∃ corr : Matrix X X K,
      ((1-corr).rank : ℝ)*R^29 ≤ (Fintype.card X : ℝ)*(8*(cc : ℝ)) ∧
      ∀ {n' l' : ℕ} (x : ℝ) (digits : Fin (n'*l') × Bool → ℤ → List Ξ),
        (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n') (l := l') x (fun i => A i * corr) digits
          ((m : ℝ)*R^((a+135 : ℕ) : ℝ)) ((2 : ℝ)^((m : ℝ)*R^((a+135 : ℕ) : ℝ))))) :
    ∃ corr : Matrix X X K,
      ((1-corr).rank : ℝ)*R^29 ≤ (Fintype.card X : ℝ)*(8*(cc : ℝ)) ∧
      ∀ {n' l' : ℕ} (x : ℝ) (digits : Fin (n'*l') × Bool → ℤ → List Ξ),
        (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n') (l := l') x (fun i => A i * corr) digits
          ((m : ℝ)*R^((b+135 : ℕ) : ℝ)) ((2 : ℝ)^((m : ℝ)*R^((b+135 : ℕ) : ℝ)))) := by
  obtain ⟨corr, hrank, hwords⟩ := h
  refine ⟨corr, hrank, ?_⟩
  intro n' l' x digits hlen
  exact registerWordRaiseAt (n := n') (l := l') m a b hR hab
    (hwords (n' := n') (l' := l') x digits hlen)

end Q484.PositiveSection
