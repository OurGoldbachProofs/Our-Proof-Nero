import Q484.Local.LiftDenominator
import Q484.Smooth.Principal

namespace Q484.Local

open scoped NumberField
open Q484.Smooth

/-- §3.4 lines 1004–1012. One principal ideal clears the lifts at every
place and frequency. Its normalized log norm is independent of their count. -/
theorem lift_family_ideal {K V I : Type*} [Field K] [NumberField K]
    {H : V → Type*} [∀ v, Fintype (H v)] (p e : ℕ) (hp : 0 < p)
    (A : ∀ v, Matrix I (H v) K) (B : ∀ v, Matrix (H v) I K)
    (ha : ∀ v i k, IsIntegral ℤ (A v i k))
    (hb : ∀ v k j, IsIntegral ℤ (B v k j)) :
    ∃ D : Ideal (𝓞 K), D = Ideal.span {(↑(p ^ (2 * e)) : 𝓞 K)} ∧ D ≠ ⊥ ∧
      normalizedLogNorm D = (2 * (e : ℝ)) * Real.log (p : ℝ) ∧
      ∀ v i j, IdealClears D
        (∑ k, A v i k / (p : K) ^ e * (B v k j / (p : K) ^ e)) := by
  refine ⟨Ideal.span {(↑(p ^ (2 * e)) : 𝓞 K)}, rfl,
    natCast_span_ne_bot (pow_pos hp _), ?_, ?_⟩
  · rw [normalizedLogNorm_natCast, Nat.cast_pow, Real.log_pow, Nat.cast_mul,
      Nat.cast_ofNat]
  · intro v i j
    apply idealClears_natCast
    rw [Nat.cast_pow]
    exact lift_common_denominator p e hp A B ha hb v i j

end Q484.Local
