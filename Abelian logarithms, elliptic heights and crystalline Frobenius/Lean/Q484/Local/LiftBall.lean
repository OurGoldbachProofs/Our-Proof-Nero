import Mathlib

namespace Q484.Local

open IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

theorem integral_of_height_one_bounds (x : K)
    (h : ∀ v : HeightOneSpectrum (NumberField.RingOfIntegers K), v.valuation K x ≤ 1) :
    IsIntegral ℤ x := by
  have hx : x ∈ (algebraMap (NumberField.RingOfIntegers K) K).range :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one (K := K) (x := x) (h := h)
  obtain ⟨y, rfl⟩ := hx
  exact (IsIntegralClosure.isIntegral ℤ K y).algebraMap

/-- FW Lemma 5.2, single receiving ball as in §3.4. The hypothesis
supplies the prescribed approximation and unit balls away from the
receiving prime. The chosen completion is identified by its unit ball.
The conclusion has the type of the fw argument of global_scaled_lift. -/
theorem integral_one_ball {V : Type*} (F : V → Type*) [∀ v, NormedField (F v)]
    [∀ v, Algebra K (F v)] (p u : ℕ) (w : V → ℝ) (disc : ℝ)
    (prime : V → HeightOneSpectrum (NumberField.RingOfIntegers K))
    (compatible : ∀ v (x : K), ‖algebraMap K (F v) x‖ ≤ 1 →
      (prime v).valuation K x ≤ 1)
    (ultra : ∀ v (a b : F v), ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (hp : ∀ v, ‖(p : F v)‖ ≤ 1)
    (fw : ∀ (v : V) (z : F v), ‖z‖ ≤ 1 → ∀ R : ℝ,
      disc ≤ R + w v * (-Real.log ((p : ℝ) ^ u)) →
      ∃ x : K, (∀ l : HeightOneSpectrum (NumberField.RingOfIntegers K),
        l ≠ prime v → l.valuation K x ≤ 1) ∧
        ‖algebraMap K (F v) x - z‖ ≤ ‖(p : F v) ^ u‖ ∧
        ∀ σ : K →+* ℂ, ‖σ x‖ ≤ Real.exp R) :
    ∀ (v : V) (z : F v), ‖z‖ ≤ 1 → ∀ R : ℝ,
      disc ≤ R + w v * (-Real.log ((p : ℝ) ^ u)) →
      ∃ x : K, IsIntegral ℤ x ∧ ‖algebraMap K (F v) x - z‖ ≤ ‖(p : F v) ^ u‖ ∧
        ∀ σ : K →+* ℂ, ‖σ x‖ ≤ Real.exp R := by
  intro v z hz R hR
  obtain ⟨x, away, close, arch⟩ := fw v z hz R hR
  refine ⟨x, integral_of_height_one_bounds x ?_, close, arch⟩
  intro l
  by_cases hl : l = prime v
  · subst l
    apply compatible v x
    have hr : ‖(p : F v) ^ u‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hp v)
    have he := ultra v (algebraMap K (F v) x - z) z
    rw [sub_add_cancel] at he
    exact he.trans (max_le (close.trans hr) hz)
  · exact away l hl

end Q484.Local
