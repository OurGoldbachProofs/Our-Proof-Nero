import Mathlib

namespace Q484.Smooth

/- Paper lines 518–525. Index a cell from its first grid point, rounding
   the left endpoint upwards. The two inequalities use integer units. -/
def gridIndex (N D a r : ℕ) : ℕ := (a * N + (D - 1)) / D + r

theorem gridBounds (N D a r : ℕ) (hD : 0 < D) (hr : r < N / D) :
    a * N ≤ gridIndex N D a r * D ∧ gridIndex N D a r * D < (a + 1) * N := by
  have hm := Nat.mod_lt (a * N + (D - 1)) hD
  have he := Nat.div_add_mod (a * N + (D - 1)) D
  rw [Nat.mul_comm D] at he
  have hb := (Nat.le_div_iff_mul_le hD).mp (Nat.succ_le_of_lt hr)
  rw [Nat.succ_mul] at hb
  unfold gridIndex
  rw [Nat.add_mul, Nat.succ_mul]
  omega

variable {N s : ℕ}

theorem gridCell (x : Fin (2^s) × Fin (N / 2^s)) :
    gridIndex N (2^s) x.1.val x.2.val * 2^s / N = x.1.val := by
  have h := gridBounds N (2^s) x.1.val x.2.val (by positivity) x.2.isLt
  have hn : 0 < N := lt_of_lt_of_le (Nat.zero_lt_of_lt x.2.isLt) (Nat.div_le_self _ _)
  exact Nat.le_antisymm
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hn).mpr h.2))
    ((Nat.le_div_iff_mul_le hn).mpr h.1)

def dyadicEmbedding (N s : ℕ) : (Fin (2^s) × Fin (N / 2^s)) ↪ Fin N where
  toFun x := ⟨gridIndex N (2^s) x.1.val x.2.val, by
    have h := (gridBounds N (2^s) x.1.val x.2.val (by positivity) x.2.isLt).2
    have ht := lt_of_lt_of_le h (Nat.mul_le_mul_right N (Nat.succ_le_of_lt x.1.isLt))
    rw [Nat.mul_comm (2^s) N] at ht
    exact Nat.lt_of_mul_lt_mul_right ht⟩
  inj' := by
    intro x y h
    have he : gridIndex N (2^s) x.1.val x.2.val =
        gridIndex N (2^s) y.1.val y.2.val := congrArg Fin.val h
    have ha := gridCell x
    rw [he, gridCell y] at ha
    apply Prod.ext
    · exact Fin.ext ha.symm
    · unfold gridIndex at he
      rw [ha] at he
      exact Fin.ext (Nat.add_left_cancel he)

theorem dyadicRead (x : Fin (2^s) × Fin (N / 2^s)) {j : ℕ} (hj : j ≤ s) :
    ((dyadicEmbedding N s x).val * 2^j / N) % 2 = (x.1.val / 2^(s-j)) % 2 := by
  have hd : 0 < 2^(s-j) := by positivity
  have hp : 2^s = 2^j * 2^(s-j) := by rw [← pow_add, Nat.add_sub_of_le hj]
  have hc : (dyadicEmbedding N s x).val * 2^s / N = x.1.val := gridCell x
  rw [← hc, Nat.div_div_eq_div_mul]
  generalize (dyadicEmbedding N s x).val = a
  rw [hp, ← Nat.mul_assoc,
    Nat.mul_div_mul_right _ _ hd]

theorem dyadicCard (N s m H : ℕ) :
    Fintype.card (Fin H × (Fin m → Fin (2^s) × Fin (N / 2^s))) =
      2^(m*s) * (H * (N / 2^s)^m) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_pow]
  rw [Nat.mul_comm m s, pow_mul]
  ring

end Q484.Smooth
