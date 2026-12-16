import Mathlib

namespace Q484.Crystal
open Polynomial

theorem trace_valuation_root {L : Type*} [Field L] [IsAlgClosed L]
    (B : ValuationSubring L) (a b : B) : ∃ x : B, x^2 + a*x + b = 0 := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root
    (C (1 : L) * X^2 + C (a : L) * X + C (b : L))
    (by rw [degree_quadratic one_ne_zero]; norm_num)
  have e : x^2 + (a : L)*x + (b : L) = 0 := by
    simpa [IsRoot] using hx
  have hm : x ∈ B := by
    rcases B.mem_or_inv_mem x with h|h
    · exact h
    by_cases hz : x = 0
    · rw [hz]; exact B.zero_mem
    have he : x = -((a : L) + (b : L)*x⁻¹) := by
      apply mul_right_cancel₀ hz
      rw [neg_mul,add_mul,mul_assoc,inv_mul_cancel₀ hz,mul_one]
      linear_combination e
    rw [he]
    exact (-(a + b * (⟨x⁻¹,h⟩ : B))).property
  refine ⟨⟨x,hm⟩,Subtype.ext ?_⟩
  change x^2 + (a : L)*x + (b : L) = 0
  exact e

end Q484.Crystal

