import Mathlib

namespace Q484.Signed
open PowerSeries
noncomputable section
variable {K : Type*} [Field K]

private def chartRhs (E : WeierstrassCurve K) (t w : PowerSeries K) :
    PowerSeries K × PowerSeries K :=
  (1 - C E.a₂ * t ^ 2 - 2 * C E.a₄ * t * w - 3 * C E.a₆ * w ^ 2,
   3 * t ^ 2 + 2 * C E.a₂ * t * w + C E.a₄ * w ^ 2)

private def chartCoeff (E : WeierstrassCurve K) : ℕ → K × K
  | 0 => (0, 0)
  | n + 1 =>
    let prev := fun i => if _h : i < n + 1 then chartCoeff E i else (0, 0)
    let rhs := chartRhs E (PowerSeries.mk fun i => (prev i).1)
      (PowerSeries.mk fun i => (prev i).2)
    (coeff n rhs.1 / (n + 1 : K), coeff n rhs.2 / (n + 1 : K))
termination_by n => n

private def agreeTo (n : ℕ) (f g : PowerSeries K) : Prop :=
  ∀ i ≤ n, coeff i f = coeff i g

private theorem agreeTo.refl (n : ℕ) (f : PowerSeries K) : agreeTo n f f :=
  fun _ _ => rfl

private theorem agreeTo.mul {n : ℕ} {f g u v : PowerSeries K}
    (hf : agreeTo n f g) (hu : agreeTo n u v) : agreeTo n (f * u) (g * v) := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have he := show j.1 + j.2 = i by simpa using hj
  rw [hf j.1 (by omega), hu j.2 (by omega)]

private theorem chartRhs_congr (E : WeierstrassCurve K) (n : ℕ)
    {t w t' w' : PowerSeries K} (ht : agreeTo n t t') (hw : agreeTo n w w') :
    coeff n (chartRhs E t w).1 = coeff n (chartRhs E t' w').1 ∧
    coeff n (chartRhs E t w).2 = coeff n (chartRhs E t' w').2 := by
  have hmul (c : PowerSeries K) {x y : PowerSeries K} (hx : agreeTo n x y) :=
    ((agreeTo.refl n c).mul hx) n le_rfl
  have htw (c : PowerSeries K) :=
    (((agreeTo.refl n c).mul ht).mul hw) n le_rfl
  simp only [chartRhs, pow_two, map_sub, map_add]
  rw [hmul (C E.a₂) (ht.mul ht), htw (2 * C E.a₄),
    hmul (3 * C E.a₆) (hw.mul hw), hmul 3 (ht.mul ht),
    htw (2 * C E.a₂), hmul (C E.a₄) (hw.mul hw)]
  exact ⟨rfl, rfl⟩

/-- Successive coefficients of both coordinates depend only on earlier pairs. -/
theorem sigma_chart_ode_exists [CharZero K] (E : WeierstrassCurve K) :
    ∃ t w : PowerSeries K, constantCoeff t = 0 ∧ constantCoeff w = 0 ∧
      derivative t = 1 - C E.a₂ * t ^ 2 - 2 * C E.a₄ * t * w - 3 * C E.a₆ * w ^ 2 ∧
      derivative w = 3 * t ^ 2 + 2 * C E.a₂ * t * w + C E.a₄ * w ^ 2 := by
  let t := PowerSeries.mk fun i => (chartCoeff E i).1
  let w := PowerSeries.mk fun i => (chartCoeff E i).2
  have step (n : ℕ) : coeff n (derivative t) = coeff n (chartRhs E t w).1 ∧
      coeff n (derivative w) = coeff n (chartRhs E t w).2 := by
    let prev := fun i => if _h : i < n + 1 then chartCoeff E i else (0, 0)
    have ht : agreeTo n (PowerSeries.mk fun i => (prev i).1) t := by
      intro i hi
      simp [prev, t, hi]
    have hw : agreeTo n (PowerSeries.mk fun i => (prev i).2) w := by
      intro i hi
      simp [prev, w, hi]
    have hn : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [coeff_derivative, coeff_derivative]
    simp only [t, w, coeff_mk]
    rw [chartCoeff]
    simp only [div_mul_cancel₀ _ hn]
    exact chartRhs_congr E n ht hw
  refine ⟨t, w, ?_, ?_, ?_, ?_⟩
  · simp [t, chartCoeff]
  · simp [w, chartCoeff]
  · ext n
    exact (step n).1
  · ext n
    exact (step n).2

/-- The coefficients of the solution are determined by the initial pair. -/
theorem sigma_chart_ode_unique [CharZero K] (E : WeierstrassCurve K)
    (t w t' w' : PowerSeries K)
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0)
    (hdt : derivative t = 1 - C E.a₂ * t ^ 2 - 2 * C E.a₄ * t * w - 3 * C E.a₆ * w ^ 2)
    (hdw : derivative w = 3 * t ^ 2 + 2 * C E.a₂ * t * w + C E.a₄ * w ^ 2)
    (ht' : constantCoeff t' = 0) (hw' : constantCoeff w' = 0)
    (hdt' : derivative t' = 1 - C E.a₂ * t' ^ 2 - 2 * C E.a₄ * t' * w' - 3 * C E.a₆ * w' ^ 2)
    (hdw' : derivative w' = 3 * t' ^ 2 + 2 * C E.a₂ * t' * w' + C E.a₄ * w' ^ 2) :
    t = t' ∧ w = w' := by
  have eq (n : ℕ) : coeff n t = coeff n t' ∧ coeff n w = coeff n w' := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simp only [coeff_zero_eq_constantCoeff, ht, ht', hw, hw', and_self]
      | succ n =>
        obtain ⟨h₁, h₂⟩ := chartRhs_congr E n (t := t) (t' := t') (w := w) (w' := w')
          (fun i hi => (ih i (Nat.lt_succ_of_le hi)).1)
          (fun i hi => (ih i (Nat.lt_succ_of_le hi)).2)
        have hn : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        constructor
        · apply mul_right_cancel₀ hn
          rw [← coeff_derivative, ← coeff_derivative, hdt, hdt']
          exact h₁
        · apply mul_right_cancel₀ hn
          rw [← coeff_derivative, ← coeff_derivative, hdw, hdw']
          exact h₂
  constructor
  · ext n
    exact (eq n).1
  · ext n
    exact (eq n).2

end
end Q484.Signed
