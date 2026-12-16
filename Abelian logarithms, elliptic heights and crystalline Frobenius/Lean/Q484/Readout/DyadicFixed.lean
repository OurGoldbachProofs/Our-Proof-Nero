import Mathlib

namespace Q484.Readout

variable {F σ : Type*} [Field F]

theorem dyadicFixed_coeff (ψ τ : F →+* ℂ) {i : F} (hi : ψ i = τ i)
    {bits : ℕ} {x : F} (hx : ∃ l n : ℤ, (2 : F) ^ bits * x = (l : F) + (n : F) * i) :
    ψ x = τ x := by
  obtain ⟨l,n,h⟩ := hx
  have hψ := congrArg ψ h
  have hτ := congrArg τ h
  simp only [map_mul, map_pow, map_ofNat, map_add, map_intCast, hi] at hψ hτ
  exact mul_left_cancel₀ (pow_ne_zero bits (by norm_num : (2 : ℂ) ≠ 0)) (hψ.trans hτ.symm)

theorem dyadicFixed (ψ τ : F →+* ℂ) {i : F} (hi : ψ i = τ i)
    {bits : ℕ} {q : MvPolynomial σ F}
    (hq : ∀ j, ∃ l n : ℤ, (2 : F) ^ bits * q.coeff j = (l : F) + (n : F) * i) :
    MvPolynomial.map ψ q = MvPolynomial.map τ q := by
  apply MvPolynomial.ext
  intro j
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  exact dyadicFixed_coeff ψ τ hi (hq j)

end Q484.Readout
