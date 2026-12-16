import Q484.HeightGrid.SeriesInverseJet
import Q484.HeightGrid.JetMarkedLayer

namespace Q484.HeightGrid
open MvPolynomial
noncomputable section
variable {F I J K V : Type} [Field F] [NormedField K]

/-- The j-th summand of X has xi order j. The cutoff is imposed on the
sum of the orders, not separately on each of the n factors. -/
def xiPower {L : ℕ} (X₀ : Fin (L+1) → MvPolynomial V F) (n k : ℕ) :=
  ∑ u ∈ (Finset.univ : Finset (Fin n → Fin (L+1))).filter
    (fun u => ∑ i, (u i).val ≤ k), ∏ i, X₀ (u i)

theorem xiPower_full {L : ℕ} (X₀ : Fin (L+1) → MvPolynomial V F) (n k : ℕ)
    (h : n * L ≤ k) : xiPower X₀ n k = (∑ j, X₀ j)^n := by
  have hu (u : Fin n → Fin (L+1)) : ∑ i, (u i).val ≤ k := by
    refine le_trans ?_ h
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => (Nat.le_of_lt_succ (u i).isLt))
  unfold xiPower
  rw [Finset.filter_true_of_mem (fun u _ => hu u)]
  have he : (∑ j, X₀ j)^n = ∏ _i : Fin n, ∑ j, X₀ j := by simp
  rw [he, Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem xiPower_degree {L : ℕ} (X₀ : Fin (L+1) → MvPolynomial V F)
    (hd : ∀ j, (X₀ j).totalDegree ≤ j.val) (n k : ℕ) :
    (xiPower X₀ n k).totalDegree ≤ k := by
  unfold xiPower
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun u hu => ?_)
  exact (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum (fun i _ => hd (u i))).trans (Finset.mem_filter.mp hu).2)

theorem xiPower_norm {L : ℕ} (X₀ : Fin (L+1) → MvPolynomial V F)
    (φ : MvPolynomial V F →+* K) (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    {M : ℝ} (hm : 0 ≤ M) (hx : ∀ j, ‖φ (X₀ j)‖ ≤ M) (n k : ℕ) :
    ‖φ (xiPower X₀ n k)‖ ≤ M^n := by
  classical
  unfold xiPower
  rw [map_sum]
  suffices ∀ s : Finset (Fin n → Fin (L+1)), ‖∑ u ∈ s, φ (∏ i, X₀ (u i))‖ ≤ M^n from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, norm_zero]; positivity
  | @insert u s hu ih =>
    rw [Finset.sum_insert hu]
    refine (ultra _ _).trans (max_le ?_ ih)
    rw [map_prod, norm_prod]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => norm_nonneg (φ (X₀ (u i)))) (fun i _ => hx (u i))

variable {L : ℕ}
def stationInverse (i : I) (X₀ : Fin (L+1) → MvPolynomial (MarkParam I J) F)
    (k : ℕ) : MarkSeries I J F Unit where
  terms h := if h = 0 then ∅ else {()}
  jet h _ := -xiPower X₀ (h-1) k
  index _ _ _ := .inr i

theorem stationInverse_degree (i : I) (X₀ : Fin (L+1) → MvPolynomial (MarkParam I J) F)
    (hd : ∀ j, (X₀ j).totalDegree ≤ j.val) (k h : ℕ) (u : Unit) :
    ((stationInverse i X₀ k).jet h u).totalDegree ≤ k := by
  simpa [stationInverse] using xiPower_degree X₀ hd (h-1) k

theorem stationInverse_layer (i : I) (X₀ : Fin (L+1) → MvPolynomial (MarkParam I J) F)
    (k : ℕ) (c : I → F) (n : ℕ) :
    (stationInverse i X₀ k).layer c (n+1) =
      -(C (c i)^(n+1) * xiPower X₀ n k) := by
  simp [stationInverse, MarkSeries.layer, markedLayer, smallCoordinate, mul_comm]

theorem stationInverse_norm (i : I) (X₀ : Fin (L+1) → MvPolynomial (MarkParam I J) F)
    (φ : MvPolynomial (MarkParam I J) F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    {M : ℝ} (hm : 0 ≤ M) (hx : ∀ j, ‖φ (X₀ j)‖ ≤ M)
    (R : MarkParam I J → ℝ) (hr : 0 ≤ R (.inr i)) (hrm : M * R (.inr i) ≤ 1)
    (k h : ℕ) (u : Unit) (hu : u ∈ (stationInverse i X₀ k).terms h) :
    ‖φ ((stationInverse i X₀ k).jet h u)‖ *
      ∏ j, R ((stationInverse i X₀ k).index h u j) ≤ R (.inr i) := by
  cases h with
  | zero => simp [stationInverse] at hu
  | succ n =>
    simp only [stationInverse, Nat.add_sub_cancel, map_neg, norm_neg, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    refine (mul_le_mul_of_nonneg_right (xiPower_norm X₀ φ ultra hm hx n k) (pow_nonneg hr _)).trans ?_
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    exact mul_le_of_le_one_left hr (pow_le_one₀ (mul_nonneg hm hr) hrm)

theorem stationInverse_sum [CompleteSpace K]
    (i : I) (X₀ : Fin (L+1) → MvPolynomial (MarkParam I J) F)
    (c : I → F) (φ : MvPolynomial (MarkParam I J) F →+* K)
    (hc : φ (C (c i)) ≠ 0) (radius : ‖φ (C (c i)) * φ (∑ j, X₀ j)‖ < 1) :
    HasSum (fun h => φ ((stationInverse i X₀ ((h-1)*L)).layer c h))
      (φ (∑ j, X₀ j) - (φ (C (c i)))⁻¹)⁻¹ := by
  apply (hasSum_nat_add_iff' 1).mp
  have hzero : (stationInverse i X₀ 0).layer c 0 = 0 := by
    simp [MarkSeries.layer, markedLayer, stationInverse]
  simpa [stationInverse_layer, xiPower_full X₀ _ _ (le_refl _), hzero]
    using inverseLayer_sum (φ (∑ j, X₀ j)) (φ (C (c i))) hc radius

theorem xiPower_error (X₀ : Fin (L+1) → MvPolynomial V F)
    (φ : MvPolynomial V F →+* K) (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    {M r : ℝ} (hm : 0 ≤ M) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hx : ∀ j, ‖φ (X₀ j)‖ ≤ M * r^j.val) (n k : ℕ) :
    ‖φ ((∑ j, X₀ j)^n) - φ (xiPower X₀ n k)‖ ≤ M^n * r^(k+1) := by
  classical
  have he : (∑ j, X₀ j)^n = ∏ _i : Fin n, ∑ j, X₀ j := by simp
  rw [he, Finset.prod_univ_sum, Fintype.piFinset_univ]
  unfold xiPower
  suffices ∀ s : Finset (Fin n → Fin (L+1)),
      ‖φ (∑ u ∈ s, ∏ i, X₀ (u i)) -
        φ (∑ u ∈ s.filter (fun u => ∑ i, (u i).val ≤ k), ∏ i, X₀ (u i))‖ ≤
          M^n * r^(k+1) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.filter_empty, Finset.sum_empty, sub_self, norm_zero]; positivity
  | @insert u s hu ih =>
    rw [Finset.sum_insert hu, Finset.filter_insert, map_add]
    by_cases hu' : ∑ i, (u i).val ≤ k
    · rw [if_pos hu', Finset.sum_insert (fun h => hu (Finset.mem_filter.mp h).1),
        map_add, add_sub_add_left_eq_sub]
      exact ih
    · rw [if_neg hu', add_sub_assoc]
      refine (ultra _ _).trans (max_le ?_ ih)
      rw [map_prod, norm_prod]
      refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg (φ (X₀ (u i))))
        (fun i _ => hx (u i))).trans ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr hr' (Nat.lt_of_not_ge hu')) (pow_nonneg hm _)

theorem stationInverse_layer_error
    (i : I) (X₀ : Fin (L+1) → MvPolynomial (MarkParam I J) F)
    (c : I → F) (φ : MvPolynomial (MarkParam I J) F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    {M r : ℝ} (hm : 0 ≤ M) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hx : ∀ j, ‖φ (X₀ j)‖ ≤ M * r^j.val) (n k : ℕ) :
    ‖-(φ (C (c i))^(n+1) * φ (∑ j, X₀ j)^n) -
      φ ((stationInverse i X₀ k).layer c (n+1))‖ ≤
        ‖φ (C (c i))‖^(n+1) * (M^n * r^(k+1)) := by
  rw [stationInverse_layer, map_neg, map_mul, map_pow, neg_sub_neg, norm_sub_rev,
    ← mul_sub, norm_mul, norm_pow, ← map_pow]
  exact mul_le_mul_of_nonneg_left (xiPower_error X₀ φ ultra hm hr hr' hx n k) (by positivity)

theorem stationInverse_error
    (i : I) (X₀ : Fin (L+1) → MvPolynomial (MarkParam I J) F)
    (c : I → F) (φ : MvPolynomial (MarkParam I J) F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    {M r : ℝ} (hm : 0 ≤ M) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hx : ∀ j, ‖φ (X₀ j)‖ ≤ M * r^j.val) (k : ℕ)
    (hc : φ (C (c i)) ≠ 0) (hmul : ‖φ (C (c i))‖ * M ≤ 1)
    {gain m P : ℝ} (hg : 0 < gain) (hp : 0 ≤ P) (hmp : m ≤ P)
    (small : ‖φ (C (c i))‖ ≤ (2:ℝ)^m * (2:ℝ)^(-gain))
    (radius : ‖φ (C (c i)) * φ (∑ j, X₀ j)‖ ≤ (2:ℝ)^(-gain)) :
    ‖(φ (∑ j, X₀ j) - (φ (C (c i)))⁻¹)⁻¹ -
      φ (jetCut ((stationInverse i X₀ k).layer c) (seriesCutOrder gain P))‖ ≤
        max ((2:ℝ)^(-40 * P)) (‖φ (C (c i))‖ * r^(k+1)) := by
  have hfinite (A : ℕ) :
      ‖(∑ n ∈ Finset.range A, -(φ (C (c i))^(n+1) * φ (∑ j, X₀ j)^n)) -
        φ (jetCut ((stationInverse i X₀ k).layer c) A)‖ ≤ ‖φ (C (c i))‖ * r^(k+1) := by
    induction A with
    | zero =>
      simp [jetCut, MarkSeries.layer, markedLayer, stationInverse]
      <;> positivity
    | succ n ih =>
      unfold jetCut at ih ⊢
      rw [Finset.sum_range_succ, Finset.sum_range_succ (n := n+1), map_add, add_sub_add_comm]
      refine (ultra _ _).trans (max_le ih ?_)
      refine (stationInverse_layer_error i X₀ c φ ultra hm hr hr' hx n k).trans ?_
      rw [pow_succ', mul_assoc, ← mul_assoc (‖φ (C (c i))‖^n), ← mul_pow]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hmul)) (norm_nonneg _)
  have hmain := inverseLayer_budget ultra _ _ hc hg hp hmp small radius
  exact (show ∀ a b d : K, ‖a - d‖ ≤ max ‖a-b‖ ‖b-d‖ from fun a b d => by
    simpa only [sub_add_sub_cancel] using ultra (a-b) (b-d)) _ _ _ |>.trans
      (max_le_max hmain (hfinite _))

end
end Q484.HeightGrid
