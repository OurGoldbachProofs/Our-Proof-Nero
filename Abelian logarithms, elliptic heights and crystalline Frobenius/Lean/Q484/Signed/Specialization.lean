import Mathlib

namespace Q484.Signed

/- Lines 3641–3659. The expressions P₀,P₁ after summing over Δ come
from the trace formulas for c₀,c₋₁. We only require generation after
taking invariants, expressed as membership in the span. -/
theorem signed_local_annihilation {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (pair : V →ₗ[R] R) (c : V) (p a P₀ P₁ : R)
    (h₀ : P₀ = (p - 1) * pair c) (h₁ : P₁ = (a - 2) * pair c)
    (hu : IsUnit (p - (a - 1) ^ 2)) (hw : IsUnit (2 - a))
    (hker : -a * P₁ + P₀ = 0 ∨ -P₁ = 0) :
    ∀ x ∈ Submodule.span R {c}, pair x = 0 := by
  have hz : pair c = 0 := by
    rcases hker with h | h
    · apply hu.mul_right_inj.mp
      rw [mul_zero, ← h, h₀, h₁]
      ring
    · apply hw.mul_right_inj.mp
      rw [mul_zero, ← h, h₁]
      ring
  intro x hx
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [map_smul, hz, smul_zero]

end Q484.Signed
