import Q484.JointCrystal.GridBounds
import Q484.JointCrystal.Comparison

namespace Q484.JointCrystal
open Q484.Crystal MvPolynomial

theorem gridEntryBound {ι : Type*} {N : ℕ} (a : ι ⊕ Fin 5 → Fin N)
    (u : ι ⊕ (Fin 2 × Fin 2)) :
    ‖gridEntries ι N a u‖ ≤ (1 + (N : ℝ)) ^ 5 := by
  rcases u with u | ⟨i,j⟩
  · change ‖((a (.inl u)).val : ℂ)‖ ≤ _
    rw [Complex.norm_natCast]
    have h : ((a (.inl u)).val : ℝ) ≤ (N : ℝ) := by exact_mod_cast (a (.inl u)).isLt.le
    exact h.trans ((le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ (by simp) (by decide : (5 : ℕ) ≠ 0)))
  · exact (gridShearBounds (fun k => a (.inr k)) i j).1

theorem gridValueBound {ι κ : Type}
    (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ) :
    ∃ c : ℝ, ∃ d : ℕ, 0 < c ∧ ∀ (N : ℕ) (i : Node ι κ N),
      ‖gridValue p i‖ ≤ c * (1 + (N : ℝ)) ^ d := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨‖algebraMap ℚ ℂ a‖ + 1, 0, by positivity, ?_⟩
    intro N i
    rw [gridValue, aeval_C, pow_zero, mul_one]
    exact le_add_of_nonneg_right zero_le_one
  | add p q hp hq =>
    obtain ⟨c,d,hc,hp⟩ := hp
    obtain ⟨b,e,hb,hq⟩ := hq
    refine ⟨c+b, max d e, by positivity, ?_⟩
    intro N i
    have hn : (1 : ℝ) ≤ 1 + (N : ℝ) := by simp
    rw [gridValue, map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((hp N i).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hn (le_max_left d e)) hc.le))
      ((hq N i).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hn (le_max_right d e)) hb.le)))
  | mul_X p u hp =>
    obtain ⟨c,d,hc,hp⟩ := hp
    refine ⟨c,d+5,hc,?_⟩
    intro N i
    rw [gridValue, map_mul, aeval_X, norm_mul, pow_add, ← mul_assoc]
    exact mul_le_mul (hp N i) (gridEntryBound i u) (norm_nonneg _) (by positivity)

end Q484.JointCrystal
