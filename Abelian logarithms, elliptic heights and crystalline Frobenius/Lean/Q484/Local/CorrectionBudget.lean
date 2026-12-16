import Mathlib

namespace Q484.Local

/-- Line 939. Row heights are joint over all arrays. The place set contains
the support of all row heights and every place over infinity or two. -/
theorem correction_row_max_sum {ι κ : Type*} (places : Finset ι) (rows : Finset κ)
    (hne : rows.Nonempty) (w : ι → ℝ) (x : κ → ι → ℝ) {H : ℝ}
    (hw : ∀ v ∈ places, 0 ≤ w v)
    (hx : ∀ i ∈ rows, ∀ v ∈ places, 0 ≤ x i v)
    (hheight : ∀ i ∈ rows, ∑ v ∈ places, w v * x i v ≤ H) :
    ∑ v ∈ places, w v * rows.sup' hne (fun i => x i v) ≤ (rows.card : ℝ) * H := by
  classical
  calc
    _ ≤ ∑ v ∈ places, w v * ∑ i ∈ rows, x i v := by
      refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (hw v hv)
      refine Finset.sup'_le hne _ fun i hi => ?_
      exact Finset.single_le_sum (fun j hj => hx j hj v hv) hi
    _ = ∑ i ∈ rows, ∑ v ∈ places, w v * x i v := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ _i ∈ rows, H := Finset.sum_le_sum hheight
    _ = _ := by simp

/-- Base-two local logarithms of two are 1 at infinity, -1 above two,
and zero elsewhere. The two normalized fibre masses are supplied by the
number field degree formula. -/
theorem correction_two_product_formula {ι : Type*} (places : Finset ι)
    (arch dyadic : ι → Prop) [DecidablePred arch] [DecidablePred dyadic]
    (w : ι → ℝ) (ha : ∑ v ∈ places.filter arch, w v = 1)
    (hd : ∑ v ∈ places.filter dyadic, w v = 1) :
    ∑ v ∈ places, w v * ((if arch v then (1 : ℝ) else 0) -
      (if dyadic v then (1 : ℝ) else 0)) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter, ha, hd, sub_self]

/-- Lines 931–939. For finite v the log radius is minus the row maximum
plus B₀ exactly when v divides two. This includes dyadic receiving places.
The numerical threshold for Fan–Wan 5.2 is D = log₂([K:ℚ] rd(K)). -/
theorem correction_radius_budget {ι κ : Type*} (places : Finset ι) (rows : Finset κ)
    (hne : rows.Nonempty) (w : ι → ℝ) (x : κ → ι → ℝ)
    (dyadic : ι → Prop) [DecidablePred dyadic] {H D : ℝ} {s : ℕ}
    (hw : ∀ v ∈ places, 0 ≤ w v)
    (hx : ∀ i ∈ rows, ∀ v ∈ places, 0 ≤ x i v)
    (hheight : ∀ i ∈ rows, ∑ v ∈ places, w v * x i v ≤ H)
    (hd : ∑ v ∈ places.filter dyadic, w v = 1)
    (hs : rows.card ≤ s) (hH : 0 ≤ H) :
    D + 1 ≤ ∑ v ∈ places, w v *
      ((if dyadic v then (↑⌈(s : ℝ) * H + D⌉ : ℝ) + 1 else 0) -
        rows.sup' hne (fun i => x i v)) := by
  have hm := correction_row_max_sum places rows hne w x hw hx hheight
  have hs' : (rows.card : ℝ) * H ≤ (s : ℝ) * H :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hH
  have hc := Int.le_ceil ((s : ℝ) * H + D)
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_mul, hd, one_mul]
  linarith

end Q484.Local
