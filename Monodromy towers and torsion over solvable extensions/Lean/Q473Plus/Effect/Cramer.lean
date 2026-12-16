import Q473Plus.Effect.MinimaCoordinates
namespace Q473Plus.Effect.RankTables
open Matrix
variable {r : ℕ}

theorem numerator_entry (P A : Matrix (Fin r) (Fin r) ℤ) (u v : Fin r) :
    (numerator P * A * P) u v =
      P.det.sign * (P.updateCol u (fun j => (A * P) j v)).det := by
  rw [numerator,Matrix.mul_assoc,smul_mul_assoc,Matrix.smul_apply,smul_eq_mul,
    ← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec]
  rfl

theorem cramer_volume (P A : Matrix (Fin r) (Fin r) ℤ) (u v : Fin r)
    (M a : ℕ) (volume : ℝ) (hv : 0 < volume)
    (length : (Fin r → ℤ) → ℝ) (nonneg : ∀ x, 0 ≤ length x)
    (had : ∀ B : Matrix (Fin r) (Fin r) ℤ,
      |(B.det : ℝ)| * volume ≤ ∏ j, length (fun l => B l j))
    (op : ∀ j, length (fun i => (A * P) i j) ≤ M * length (fun i => P i j)) :
    |((numerator P * A * P) u v : ℝ) / (↑(a + 1 : ℕ) : ℝ)| *
        (volume * length (fun i => P i u)) ≤
      (M : ℝ) * length (fun i => P i v) * ∏ j, length (fun l => P l j) := by
  let B := P.updateCol u (fun j => (A * P) j v)
  have hsign : |(P.det.sign : ℝ)| ≤ 1 := by
    have hs : |P.det.sign| ≤ (1:ℤ) := by
      rcases lt_trichotomy P.det 0 with h|h|h
      · simp [Int.sign_eq_neg_one_of_neg h]
      · simp [h]
      · simp [Int.sign_eq_one_of_pos h]
    exact_mod_cast hs
  have bound : |((numerator P * A * P) u v : ℝ) / (↑(a + 1 : ℕ) : ℝ)| ≤ |(B.det : ℝ)| := by
    rw [numerator_entry, Int.cast_mul, abs_div, abs_mul, abs_of_pos (by positivity : 0 < (↑(a+1:ℕ) : ℝ))]
    refine (div_le_self (by positivity) (by simp)).trans ?_
    exact mul_le_of_le_one_left (abs_nonneg _) hsign
  have other : (∏ j ∈ Finset.univ.erase u, length (fun l => B l j)) =
      ∏ j ∈ Finset.univ.erase u, length (fun l => P l j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have h := (Finset.mem_erase.mp hj).1
    simp [B,Matrix.updateCol_ne h]
  have h := (mul_le_mul_of_nonneg_right bound hv.le).trans (had B)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u),other] at h
  have q : length (fun l => B l u) ≤ M * length (fun l => P l v) := by
    simpa [B] using op v
  have hh := h.trans (mul_le_mul_of_nonneg_right q
    (Finset.prod_nonneg fun j _ => nonneg _))
  rw [← mul_assoc, ← Finset.mul_prod_erase _ (fun j => length (fun l => P l j)) (Finset.mem_univ u)]
  exact (mul_le_mul_of_nonneg_right hh (nonneg _)).trans_eq (by ring)

end Q473Plus.Effect.RankTables
