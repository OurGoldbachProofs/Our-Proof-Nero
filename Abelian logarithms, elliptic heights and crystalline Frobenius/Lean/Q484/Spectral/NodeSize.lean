import Mathlib

namespace Q484.Spectral
open Real

variable {s d t : ℕ} {U diam w : ℝ}

/-- The dimension term of NodeOrbitData.bounds, with the actual
parenthesization used in the node estimate. -/
theorem nodeSize (hU : 40 ≤ U) (hs : (s : ℝ) ≤ U) (hd : log d / log 2 ≤ U)
    (ht : (t : ℝ) ≤ 2 * U ^ 100) (ha : diam ≤ 2) (hw : 0 ≤ w)
    (hb : w ≤ diam * (t * (3 * (s : ℝ) + 2 * (log d / log 2)))) :
    let A := diam * (t * (3 * (s : ℝ) + 2 * (log d / log 2)))
    0 ≤ w + A ∧ w + A ≤ U ^ 102 := by
  intro A
  have hu : 0 ≤ U := by linarith
  have hlog : 0 ≤ log (d : ℝ) := by
    by_cases h : d = 0
    · simp [h]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
  have hn : 0 ≤ 3 * (s : ℝ) + 2 * (log d / log 2) := by positivity
  have hA : A ≤ 2 * (2 * U ^ 100 * (5 * U)) := by
    unfold A
    exact mul_le_mul ha (mul_le_mul ht (by linarith only [hs, hd]) hn (by positivity))
      (mul_nonneg (Nat.cast_nonneg _) hn) (by norm_num)
  refine ⟨add_nonneg hw (hw.trans hb), ?_⟩
  calc
    w + A ≤ A + A := add_le_add hb le_rfl
    _ ≤ 2 * (2 * U ^ 100 * (5 * U)) + 2 * (2 * U ^ 100 * (5 * U)) :=
      add_le_add hA hA
    _ = 40 * U ^ 101 := by ring
    _ ≤ U * U ^ 101 := mul_le_mul_of_nonneg_right hU (by positivity)
    _ = U ^ 102 := by ring

theorem nodeSizeSmall {A tol D : ℝ} (hU : 40 ≤ U)
    (h : 0 ≤ w + A ∧ w + A ≤ U ^ 102)
    (hsmall : (3 / log 2) * tol + D⁻¹ ≤ (U ^ 102)⁻¹) :
    0 ≤ w + A ∧ ((3 / log 2) * tol + D⁻¹) * (w + A) ≤ 1 := by
  have hu : 0 < U := by linarith
  refine ⟨h.1, ?_⟩
  exact (mul_le_mul hsmall h.2 h.1 (by positivity)).trans_eq
    (inv_mul_cancel₀ (by positivity))

end Q484.Spectral
