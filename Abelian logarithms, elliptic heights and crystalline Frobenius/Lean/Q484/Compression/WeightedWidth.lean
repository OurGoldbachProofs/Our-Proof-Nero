import Mathlib

namespace Q484.Compression

theorem weightedWidth {k P N : ℕ} (U : Fin k → ℕ) (B V q : ℕ)
    (R : ℝ) (hR : 1 ≤ R) (hN : N = P^k)
    (hU : ∀ t, (U t : ℝ) ≤ P * R^40)
    (hq : R^(8+40*k) * B * V ≤ (q : ℝ)) :
    R^8 * ((B * ((∏ t, U t) * V) : ℕ) : ℝ) ≤ ((N * q : ℕ) : ℝ) := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hprod : (∏ t, (U t : ℝ)) ≤ ((P : ℝ) * R^40)^k := by
    calc
      _ ≤ ∏ _t : Fin k, ((P : ℝ) * R^40) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun t _ => hU t)
      _ = _ := by simp
  rw [hN]
  push_cast
  calc
    _ ≤ R^8 * ((B : ℝ) * (((P : ℝ) * R^40)^k * V)) := by gcongr
    _ = (P : ℝ)^k * (R^(8+40*k) * B * V) := by
      rw [pow_add, pow_mul, mul_pow]
      ring
    _ ≤ _ := by gcongr

theorem weightedSlots {slots dirs U : ℕ} {R : ℝ} (hR : 1 ≤ R)
    (h : 16 * (U : ℝ)^501 ≤ R) (hf : slots ≤ U) (hd : 1 + dirs ≤ U^500) :
    16 * (slots : ℝ) * (1 + dirs) ≤ R^5 := by
  have hd' : (1 : ℝ) + dirs ≤ (U : ℝ)^500 := by exact_mod_cast hd
  calc
    _ ≤ 16 * (U : ℝ) * (U : ℝ)^500 := by gcongr
    _ = 16 * (U : ℝ)^501 := by rw [pow_succ (U : ℝ) 500]; ring
    _ ≤ R := h
    _ ≤ R^5 := le_self_pow₀ hR (by decide)

end Q484.Compression

