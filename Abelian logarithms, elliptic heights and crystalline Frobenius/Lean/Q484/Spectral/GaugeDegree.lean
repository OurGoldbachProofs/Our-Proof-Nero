import Q484.Spectral.LaurentChain

namespace Q484.Spectral
open Polynomial

variable {K ι κ : Type*} [Field K] {A : ℕ}

/-- A used transition has displacement in [0,r), regardless of the packing width. -/
theorem blockGauge_degree (r s j : ℕ) (c : Fin A → Matrix ι κ K) :
    entryDegreeLE (blockGauge r s j c) ((r - 1)^2) := by
  intro u v
  simp only [blockGauge, Matrix.of_apply, gaugeMatrix]
  split
  · by_cases h : ∀ i : Fin A, transitionPair j u.1.2.val v.1.2.val ≠
        (↑(i.val % r), ↑(i.val / r))
    · rw [assignedTransition_unused _ _ _ h]
      simp [gaugePolynomial]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      have he := congrArg Prod.fst (not_not.mp hi)
      simp only [transitionPair] at he
      have hu := u.1.1.isLt
      have hm := Nat.mod_lt i.val (show 0 < r by omega)
      have hb : |(u.1.2.val : ℤ) - v.1.2.val - u.1.1.val| ≤
          ((r - 1 : ℕ) : ℤ) := abs_le.mpr (by omega)
      have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs, ← Int.natCast_pow] at hs
      unfold gaugePolynomial
      apply natDegree_mul_le.trans
      rw [natDegree_C, add_zero, natDegree_X_pow]
      omega
  · simp

theorem correctedBlock_degree_sharp (r s j : ℕ) (c : Fin A → Matrix ι κ K)
    (D : Matrix ((Fin r × Fin (packingBound A r s)) × ι)
      ((Fin r × Fin (packingBound A r s)) × κ) K) :
    entryDegreeLE (blockGauge r s j c + D.map Polynomial.C) ((r - 1)^2) := by
  intro u v
  rw [Matrix.add_apply]
  exact (natDegree_add_le _ _).trans (max_le (blockGauge_degree r s j c u v) (by simp))

end Q484.Spectral
