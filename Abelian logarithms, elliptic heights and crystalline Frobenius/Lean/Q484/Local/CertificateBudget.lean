import Q484.Local.Proximity
import Q484.Local.CoefficientHeight

namespace Q484.Local
open NumberField Module Finset
variable {F Fac Lab : Type*} [Field F] [NumberField F] [Fintype Fac] [Fintype Lab]

/-- Sum the finite-place thresholds across all factors. -/
noncomputable def certificateThreshold (g : ℕ) (cost : FinitePlace F → Fac → Finset Lab → ℝ)
    (base : FinitePlace F → ℝ) (l : FinitePlace F) : ℝ :=
  base l + ∑ j, ∑ S ∈ powersetCard (g+1) (univ : Finset Lab), cost l j S

theorem certificateThreshold_nonneg (g : ℕ) (cost : FinitePlace F → Fac → Finset Lab → ℝ)
    (base : FinitePlace F → ℝ) (hb : ∀ l, 0 ≤ base l)
    (hc : ∀ l j, ∀ S ∈ powersetCard (g+1) (univ : Finset Lab), 0 ≤ cost l j S)
    (l : FinitePlace F) : 0 ≤ certificateThreshold g cost base l :=
  add_nonneg (hb l) (sum_nonneg fun j _ => sum_nonneg (hc l j))

theorem certificateThreshold_factor (g : ℕ) (cost : FinitePlace F → Fac → Finset Lab → ℝ)
    (base : FinitePlace F → ℝ)
    (hc : ∀ l j, ∀ S ∈ powersetCard (g+1) (univ : Finset Lab), 0 ≤ cost l j S)
    (l : FinitePlace F) (j : Fac) :
    base l + ∑ S ∈ powersetCard (g+1) (univ : Finset Lab), cost l j S ≤
      certificateThreshold g cost base l := by
  classical
  exact add_le_add le_rfl (single_le_sum (fun k _ => sum_nonneg (hc l k)) (mem_univ j))

/-- The infinite-place contribution of the base is charged only once.
The finite absolute values already carry the local degrees. -/
theorem certificateBudget (g : ℕ) (cost : FinitePlace F → Fac → Finset Lab → ℝ)
    (base : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (C H : ℝ) (hbase : ∀ r, coefficientCost r base aa ≤ H)
    (hc : ∀ j, ∀ S ∈ powersetCard (g+1) (univ : Finset Lab),
      ∀ r : Finset (FinitePlace F), ∑ l ∈ r, cost l j S / finrank ℚ F ≤ C)
    (r : Finset (FinitePlace F)) :
    coefficientCost r (certificateThreshold g cost base) aa ≤
      H + (Fintype.card Fac : ℝ) * ((Fintype.card Lab).choose (g+1) : ℝ) * C := by
  classical
  have h (j : Fac) :
      ∑ l ∈ r, (∑ S ∈ powersetCard (g+1) (univ : Finset Lab), cost l j S) / finrank ℚ F ≤
        ((Fintype.card Lab).choose (g+1) : ℝ) * C := by
    have ht := tuple_weighted_cost (univ : Finset Lab) g r
      (fun _ => (1 : ℝ) / finrank ℚ F) (fun l S => cost l j S) C
      (fun S hS => by simpa only [one_div, inv_mul_eq_div] using hc j S hS r)
    simpa only [one_div, inv_mul_eq_div, card_univ] using ht
  have hall :
      ∑ l ∈ r, (∑ j, ∑ S ∈ powersetCard (g+1) (univ : Finset Lab), cost l j S) / finrank ℚ F ≤
        (Fintype.card Fac : ℝ) * ((Fintype.card Lab).choose (g+1) : ℝ) * C := by
    simp only [Finset.sum_div]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_div, sum_const, card_univ, nsmul_eq_mul, mul_assoc] using
      (sum_le_sum (s := univ) (fun j _ => h j))
  have hb := hbase r
  unfold coefficientCost at hb ⊢
  simp only [certificateThreshold, add_div, sum_add_distrib]
  rw [add_right_comm]
  exact add_le_add hb hall

/-- FiniteCover uses natural logarithms. Clearing the local denominator
to degree d gives the following binary cost for SelectedJet. -/
noncomputable def certificateBits (d : ℕ)
    (B C : FinitePlace F → Fac → Finset Lab → ℝ)
    (l : FinitePlace F) (j : Fac) (S : Finset Lab) : ℝ :=
  ((d : ℝ) / Real.log 2) * (B l j S + C l j S)

theorem certificateBudget_bits (g d : ℕ)
    (B C : FinitePlace F → Fac → Finset Lab → ℝ)
    (base : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (R H : ℝ) (hbase : ∀ r, coefficientCost r base aa ≤ H)
    (hc : ∀ j, ∀ S ∈ powersetCard (g+1) (univ : Finset Lab),
      ∀ r : Finset (FinitePlace F), ∑ l ∈ r, (B l j S + C l j S) / finrank ℚ F ≤ R) :
    ∀ r, coefficientCost r (certificateThreshold g (certificateBits d B C) base) aa ≤
      H + (Fintype.card Fac : ℝ) * ((Fintype.card Lab).choose (g+1) : ℝ) *
        (((d : ℝ) / Real.log 2) * R) := by
  apply certificateBudget g (certificateBits d B C) base aa _ H hbase
  intro j S hS r
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc j S hS r)
    (div_nonneg (Nat.cast_nonneg d) h2.le))
  simp only [certificateBits, Finset.mul_sum, mul_div_assoc, le_refl]

omit [Fintype Fac] in
theorem certificateBits_nonneg (g d : ℕ)
    (B C : FinitePlace F → Fac → Finset Lab → ℝ)
    (hc : ∀ l j, ∀ S ∈ powersetCard (g+1) (univ : Finset Lab), 0 ≤ B l j S + C l j S) :
    ∀ l j, ∀ S ∈ powersetCard (g+1) (univ : Finset Lab), 0 ≤ certificateBits d B C l j S :=
  fun l j S hs => mul_nonneg (div_nonneg (Nat.cast_nonneg d)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le) (hc l j S hs)

theorem certificateBits_factor (g d : ℕ)
    (B C : FinitePlace F → Fac → Finset Lab → ℝ)
    (base : FinitePlace F → ℝ)
    (hc : ∀ l j, ∀ S ∈ powersetCard (g+1) (univ : Finset Lab), 0 ≤ B l j S + C l j S)
    (l : FinitePlace F) (j : Fac) :
    (2 : ℝ) ^ base l *
        (Real.exp (∑ S ∈ powersetCard (g+1) (univ : Finset Lab), (B l j S + C l j S))) ^ d ≤
      (2 : ℝ) ^ certificateThreshold g (certificateBits d B C) base l := by
  have h := certificateThreshold_factor g (certificateBits d B C) base
    (certificateBits_nonneg g d B C hc) l j
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h)
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [certificateBits, ← Finset.mul_sum]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul,
    ← mul_assoc, mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
end Q484.Local


