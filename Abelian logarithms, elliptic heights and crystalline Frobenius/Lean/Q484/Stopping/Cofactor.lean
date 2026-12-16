import Q484.Stopping.PivotSize

namespace Q484.Stopping

/-- L1214. The two complex norm estimates for correcting pivot coordinates. -/
theorem pivot_cofactor_bounds {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (R : ℕ)
    (hne : A.det ≠ 0) (hA : ∀ i j, (A i j).natAbs ≤ R) :
    1 ≤ ‖(A.map (Int.castRingHom ℂ)).det‖ ∧
    ∀ i j, ‖(A.map (Int.castRingHom ℂ)).adjugate i j‖ ≤
      (n.factorial : ℝ) * ((R : ℝ) + 1) ^ n := by
  constructor
  · have hdet : (Int.castRingHom ℂ) A.det = (A.map (Int.castRingHom ℂ)).det :=
      (Int.castRingHom ℂ).map_det A
    rw [← hdet]
    change 1 ≤ ‖(A.det : ℂ)‖
    rw [Complex.norm_intCast]
    have hd : (1 : ℤ) ≤ |A.det| := by
      have := abs_pos.mpr hne
      omega
    exact_mod_cast hd
  · intro i j
    have unitBound : ∀ a b, ((1 : Matrix (Fin n) (Fin n) ℤ) a b).natAbs ≤ R + 1 := by
      intro a b
      by_cases h : a = b <;> simp [Matrix.one_apply, h]
    have bound := stopping_pivot_size A (1 : Matrix (Fin n) (Fin n) ℤ) (R + 1)
      (fun a b => Nat.le_succ_of_le (hA a b)) unitBound i j
    rw [Matrix.mul_one] at bound
    have hz : |A.adjugate i j| ≤ ((n.factorial * (R + 1) ^ n : ℕ) : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast bound
    have hadj : A.adjugate.map (Int.castRingHom ℂ) =
        (A.map (Int.castRingHom ℂ)).adjugate := (Int.castRingHom ℂ).map_adjugate A
    rw [← hadj]
    change ‖(A.adjugate i j : ℂ)‖ ≤ _
    rw [Complex.norm_intCast]
    exact_mod_cast hz

end Q484.Stopping
