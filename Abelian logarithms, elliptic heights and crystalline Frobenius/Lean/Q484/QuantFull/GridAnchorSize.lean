import Q484.Quant.Input
import Q484.Quant.Node

namespace Q484.QuantTheta
open Q484.Quant Filter MvPolynomial

theorem gridAnchorSize {ι K : Type} [Fintype ι] [DecidableEq ι]
    [NormedField K] [CharZero K] {r u : ℕ} {E : ℝ} {z : ι → K}
    (seq : QuantitativeInput r u E z) :
    ∃ b : ℕ, ∀ᶠ m : ℕ in atTop, ∀ n, coeffHeight (seq.f n) ≤ (m : ℝ) →
      (eval (seq.a n) (seq.f n)).natAbs ≤ m^b := by
  have ha : ∀ᶠ m : ℕ in atTop, ∀ a ∈ seq.anchors, ‖fun i => (a i : ℂ)‖ ≤ (m : ℝ) :=
    (eventually_all_finset _).mpr fun a _ =>
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  refine ⟨1 + (1 + r * Fintype.card ι), ?_⟩
  filter_upwards [ha, eventually_ge_atTop 1,
    eventually_ge_atTop ((r + 1) ^ Fintype.card ι)] with m hma hm hcard
  intro n hn
  have h := integerNodeBound (seq.f n) (fun i => (seq.a n i : ℂ))
    (by exact_mod_cast hm : 1 ≤ (m : ℝ)) (hma _ (seq.ha n))
    (fun t => (coeffHeight_bound _ t).trans hn) (seq.hf n).2
  rw [rationalEvalAnchor, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs,
    Int.cast_natCast] at h
  apply (Nat.cast_le (α := ℝ)).mp
  refine h.trans ?_
  rw [Nat.cast_pow, pow_add, pow_one, pow_add, pow_one, pow_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (supportCardBound _ (seq.hf n).2).trans hcard

end Q484.QuantTheta
