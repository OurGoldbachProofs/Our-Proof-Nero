import Mathlib
open MeasureTheory
open scoped Classical ENNReal
namespace SymReturns

theorem visits {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set Ω) (me : MeasurableSet E) (pos : 0 < μ E) (r : ℕ) :
    ∃ q : ℕ, r < q ∧ ∀ T : ℕ → Ω → Ω, (∀ j, MeasurePreserving (T j) μ μ) →
    μ E / 2 ≤ μ {x | r < ((Finset.range q).filter fun j => T j x ∈ E).card} := by
  have ep : 0 < μ.real E := ENNReal.toReal_pos pos.ne' (measure_ne_top μ E)
  obtain ⟨q,hq⟩ := exists_nat_gt (max (r : ℝ) (2*r / μ.real E))
  have qr : r < q := by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hq
  have big := (div_lt_iff₀ ep).mp (lt_of_le_of_lt (le_max_right _ _) hq)
  refine ⟨q, qr, ?_⟩
  intro T ht
  let u (j : ℕ) := (T j ⁻¹' E).indicator (fun _ => (1:ℝ))
  have mp (j : ℕ) : MeasurableSet (T j ⁻¹' E) := (ht j).measurable me
  have ui (j : ℕ) : Integrable (u j) μ := (integrable_const _).indicator (mp j)
  let f (x : Ω) := ∑ j ∈ Finset.range q, u j x
  have fc (x : Ω) : f x = (((Finset.range q).filter fun j => T j x ∈ E).card : ℝ) := by
    simp [f,u,Set.indicator]
  have fm : Measurable f := Finset.measurable_fun_sum _ (fun j _ => measurable_const.indicator (mp j))
  have fi : Integrable f μ := integrable_finsetSum _ (fun j _ => ui j)
  have val : ∫ x, f x ∂μ = q * μ.real E := by
    unfold f
    rw [integral_finsetSum _ (fun j _ => ui j)]
    have vu (j : ℕ) : ∫ x, u j x ∂μ = μ.real E := by
      unfold u
      rw [integral_indicator (mp j), setIntegral_const, smul_eq_mul, mul_one]
      change (μ (T j ⁻¹' E)).toReal = (μ E).toReal
      rw [(ht j).measure_preimage me.nullMeasurableSet]
    simp [vu]
  let A := {x | (r:ℝ) < f x}
  have ma : MeasurableSet A := measurableSet_lt measurable_const fm
  have eq : {x | r < ((Finset.range q).filter fun j => T j x ∈ E).card} = A := by
    ext x
    simp [A,fc]
  have hi := integral_mono fi ((integrable_const (r:ℝ)).add
      ((integrable_const (q:ℝ)).indicator ma)) (by
    intro x
    change f x ≤ (r:ℝ) + A.indicator (fun _ => (q:ℝ)) x
    by_cases h : x ∈ A
    · rw [Set.indicator_of_mem h, fc]
      have b := Finset.card_filter_le (Finset.range q) (fun j => T j x ∈ E)
      rw [Finset.card_range] at b
      exact le_trans (b := (q:ℝ)) (by exact_mod_cast b) (le_add_of_nonneg_left (by positivity))
    · rw [Set.indicator_of_notMem h,add_zero]
      exact le_of_not_gt h)
  simp only [Pi.add_apply] at hi
  rw [val,integral_add (integrable_const _) ((integrable_const _).indicator ma),
    integral_const, integral_indicator ma, setIntegral_const] at hi
  simp [smul_eq_mul] at hi
  rw [eq, ← ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top μ A), ENNReal.toReal_div]
  change μ.real E / _ ≤ μ.real A
  rw [ENNReal.toReal_ofNat]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < q by exact_mod_cast (Nat.zero_lt_of_lt qr))
  nlinarith
#print axioms visits
end SymReturns

