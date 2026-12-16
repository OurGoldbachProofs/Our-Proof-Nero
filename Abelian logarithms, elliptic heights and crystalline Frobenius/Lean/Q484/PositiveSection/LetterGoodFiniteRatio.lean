import Q484.Local.RegisterCost
import Q484.Smooth.Principal

namespace Q484.PositiveSection
open NumberField Q484.Local Q484.Smooth
open scoped NumberField

theorem letterGoodFiniteRatio {F : Type} [Field F] [NumberField F]
    (N : ℕ) [NeZero N] (g : FinitePlace F → ℝ) (G : ℝ) (hg : ∀ v, 0 ≤ g v)
    (hc : ∀ q, coefficientCost q g (fun _ => 0) ≤ G) :
    ∃ f : FinitePlace F → ℝ, (∀ v, 0 ≤ f v) ∧
      (∀ q, coefficientCost q f (fun _ => 0) ≤ G + Real.log N) ∧
      (∀ v, g v ≤ f v) ∧ ∀ (v : FinitePlace F) (t : ℕ), v ((t : F) / N) ≤ Real.exp (f v) := by
  obtain ⟨b,hb,he,ht⟩ := registerFiniteCost (Ideal.span {(N : 𝓞 F)})
    (natCast_span_ne_bot (NeZero.pos N)) (fun _ => 0)
  refine ⟨fun v => g v + b v, fun v => add_nonneg (hg v) (hb v), ?_,
    fun v => le_add_of_nonneg_right (hb v), ?_⟩
  · intro q
    have h := add_le_add (hc q) (ht q)
    simpa only [coefficientCost, Finset.sum_empty, mul_zero, Finset.sum_const_zero,
      add_zero, normalizedLogNorm_natCast, add_div, Finset.sum_add_distrib] using h
  · intro v t
    refine le_trans (he v _ (fun _ h => h) _ ?_)
      (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hg v)))
    apply idealClears_natCast
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]
    exact (integralClosure ℤ F).natCast_mem t

end Q484.PositiveSection
