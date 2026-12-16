import Q484.Local.CorrectionBudget
import Q484.Local.FiniteRows
import Q484.Local.ArchCorrection

namespace Q484.Local

/-- Lines 931–948. The inputs hf and ha are the bounds of finiteRows and
arch_correction_bound, expressed using nonnegative binary log costs.
d is the dyadic denominator cost, f the factorial denominator cost and
a the archimedean interpolation cost. The sums hd, hfac and har are
their product formula and infinite-place normalization inputs. -/
theorem corrected_joint_height {ι κ : Type*}
    (places : Finset ι) (rows : Finset κ) (hne : rows.Nonempty)
    (w : ι → ℝ) (x : κ → ι → ℝ) (H D : ℝ)
    (hw : ∀ v ∈ places, 0 ≤ w v)
    (hx : ∀ i ∈ rows, ∀ v ∈ places, 0 ≤ x i v)
    (hheight : ∀ i ∈ rows, ∑ v ∈ places, w v * x i v ≤ H)
    (dyadic : ι → Prop) [DecidablePred dyadic]
    (hd : ∑ v ∈ places.filter dyadic, w v = 1)
    (b f a y : ι → ℝ) (F A : ℝ)
    (hb : ∀ v ∈ places, 0 ≤ b v) (hf0 : ∀ v ∈ places, 0 ≤ f v)
    (ha0 : ∀ v ∈ places, 0 ≤ a v)
    (hfac : ∑ v ∈ places, w v * f v = F)
    (har : ∑ v ∈ places, w v * a v = A)
    (hH : 0 ≤ H) (hD : 0 ≤ D) :
    let B := (↑⌈(rows.card : ℝ) * H + D⌉ : ℝ) + 1
    let d := fun v => if dyadic v then B else 0
    (∀ v ∈ places, y v ≤ max ((2 : ℝ) ^ d v) ((2 : ℝ) ^ b v * 2 ^ f v) ∨
      y v ≤ (2 : ℝ) ^ b v * 2 ^ a v) →
    D + 1 ≤ ∑ v ∈ places, w v * (d v - rows.sup' hne (fun i => x i v)) ∧
    ∑ v ∈ places, w v * Real.log (max 1 (y v)) ≤
      (B + (∑ v ∈ places, w v * b v) + F + A) * Real.log 2 := by
  intro B d h
  refine ⟨correction_radius_budget places rows hne w x dyadic hw hx hheight hd le_rfl hH, ?_⟩
  have hB : 0 ≤ B := by
    have hc := Int.le_ceil ((rows.card : ℝ) * H + D)
    have hp : 0 ≤ (rows.card : ℝ) * H := by positivity
    unfold B
    linarith
  have hsum : ∑ v ∈ places, w v * d v = B := by
    simp only [d, mul_ite, mul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_mul, hd, one_mul]
  calc
    _ ≤ ∑ v ∈ places, w v * ((d v + b v + f v + a v) * Real.log 2) := by
      refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (hw v hv)
      have hdv : 0 ≤ d v := by unfold d; split <;> simp [hB]
      have hbv := hb v hv
      have hfv := hf0 v hv
      have hav := ha0 v hv
      have ht : (1 : ℝ) ≤ 2 := by norm_num
      have hu : max 1 (y v) ≤ (2 : ℝ) ^ (d v + b v + f v + a v) := by
        refine max_le (Real.one_le_rpow ht (by linarith)) ?_
        rcases h v hv with hfin | hinf
        · refine hfin.trans (max_le (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) ?_)
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
        · rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hinf
          exact hinf.trans (Real.rpow_le_rpow_of_exponent_le ht (by linarith))
      simpa only [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] using
        Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 (y v))) hu
    _ = _ := by
      simp only [← mul_assoc, ← Finset.sum_mul, mul_add, Finset.sum_add_distrib,
        hsum, hfac, har]

end Q484.Local

namespace Q484.Local

/-- Convert the output of arch_correction_bound to the second branch. -/
theorem arch_joint_height_entry {y b X Y a : ℝ} {c : ℕ}
    (hb : 0 ≤ b) (hx : 0 ≤ X)
    (hc : 1 + c * (X * (Y + 1)) ≤ (2 : ℝ) ^ a)
    (he : y ≤ (2 : ℝ) ^ b + c * (X * ((2 : ℝ) ^ b * Y + 1))) :
    y ≤ (2 : ℝ) ^ b * 2 ^ a := by
  have h := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hb
  refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity)))
  have hdiff := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) c) hx) (sub_nonneg.mpr h)
  linarith

end Q484.Local
