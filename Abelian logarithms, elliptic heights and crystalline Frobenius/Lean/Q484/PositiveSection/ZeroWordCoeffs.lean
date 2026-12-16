import Q484.Local.LiftEnvelope
import Q484.Smooth.Principal

namespace Q484.PositiveSection
open Q484.Local Q484.Smooth MvPolynomial
open scoped NumberField
variable {I F U : Type} [Field F] [NumberField F]

theorem zeroWordCoeffs (q : U → MvPolynomial I F) (bits : U → ℕ) (bitsMax : ℕ)
    (root : F) (hr : IsIntegral ℤ root) (B r₀ : ℝ)
    (hbits : ∀ u, bits u ≤ bitsMax)
    (harch : ∀ u (τ : F →+* ℂ) j, ‖τ ((q u).coeff j)‖ ≤ B * Real.exp r₀ + 2 / (2 : ℝ)^bits u)
    (hden : ∀ u j, ∃ l m : ℤ, (2 : F)^bits u * (q u).coeff j = (l : F) + (m : F) * root) :
    jointEnvelope (K := F) (fun z => ∃ u j, (q u).coeff j = z)
      (Real.log ((2^bitsMax : ℕ):ℝ) + Real.log (max 1 (B * Real.exp r₀ + 2))) := by
  apply principal_joint_envelope _ (2^bitsMax) (by positivity)
  · rintro _ ⟨u,j,rfl⟩
    apply idealClears_natCast
    obtain ⟨l,m,he⟩ := hden u j
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Nat.sub_add_cancel (hbits u), pow_add, mul_assoc, he]
    let S := (integralClosure ℤ F).toSubring
    exact S.mul_mem (S.pow_mem (by simp) _)
      (S.add_mem (by simp) (S.mul_mem (by simp) hr))
  · rintro _ ⟨u,j,rfl⟩ τ
    refine (harch u τ j).trans (add_le_add le_rfl ?_)
    exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

end Q484.PositiveSection

