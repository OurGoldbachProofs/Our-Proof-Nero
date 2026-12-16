import Q484.Crystal.FiniteLift

namespace Q484.Crystal

variable {K : Type*} [NormedField K]

private theorem small_sum_disc (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (S : Finset (ℕ × ℕ)) (g : ℕ × ℕ → K) (h : ∀ j ∈ S, ‖g j‖ < 1) :
    ‖∑ j ∈ S, g j‖ < 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (ultra _ _) (max_lt (h a (by simp))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Multiplication by a series with unit constant term preserves the
first nonzero index modulo the open unit ball. -/
theorem reduction_product_small (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (u : PowerSeries K) (hu : ∀ i, ‖u.coeff i‖ ≤ 1) (h0 : ‖u.coeff 0‖ = 1)
    (P : Polynomial K) (n : ℕ) (hl : ∀ i < n, ‖P.coeff i‖ < 1) :
    ‖PowerSeries.coeff n (u * (P : PowerSeries K))‖ < 1 ↔ ‖P.coeff n‖ < 1 := by
  let S := Finset.HasAntidiagonal.antidiagonal n
  let g : ℕ × ℕ → K := fun ij => u.coeff ij.1 * P.coeff ij.2
  have hm : (0, n) ∈ S := by simp [S]
  have ht : ‖∑ j ∈ S.erase (0,n), g j‖ < 1 := by
    apply small_sum_disc ultra
    rintro ⟨i,j⟩ hij
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hij
    have he : i + j = n := by simpa [S] using hmem
    have hj : j < n := by
      by_contra! hge
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    change ‖u.coeff i * P.coeff j‖ < 1
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hu i)) (hl j hj)
  rw [PowerSeries.coeff_mul]
  simp only [Polynomial.coeff_coe]
  change ‖∑ j ∈ S, g j‖ < 1 ↔ _
  rw [← Finset.add_sum_erase S g hm]
  have ha : ‖g (0,n)‖ = ‖P.coeff n‖ := by simp only [g, norm_mul, h0, one_mul]
  rw [← ha]
  constructor
  · intro h
    have hneg : ‖-(∑ j ∈ S.erase (0,n), g j)‖ < 1 := by rwa [norm_neg]
    have hb := lt_of_le_of_lt (ultra _ _) (max_lt h hneg)
    simpa using hb
  · exact fun h => lt_of_le_of_lt (ultra _ _) (max_lt h ht)

theorem distinguished_degree (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (s u : PowerSeries K) (P : Polynomial K) (hm : P.Monic)
    (h : s - PowerSeries.X = u * (P : PowerSeries K))
    (hu : ∀ i, ‖u.coeff i‖ ≤ 1) (h0 : ‖u.coeff 0‖ = 1)
    (n : ℕ) (hb : P.natDegree ≤ n)
    (hl : ∀ i < n, ‖PowerSeries.coeff i (s - PowerSeries.X)‖ < 1) :
    P.natDegree = n ∧ (∀ i < n, ‖P.coeff i‖ < 1) ∧
      ¬ ‖PowerSeries.coeff n (s - PowerSeries.X)‖ < 1 := by
  rw [h] at hl ⊢
  have hc : ∀ i < n, ‖P.coeff i‖ < 1 := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      exact (reduction_product_small ultra u hu h0 P i
        (fun j hj => ih j hj (hj.trans hi))).mp (hl i hi)
  have hn : ¬ ‖P.coeff P.natDegree‖ < 1 := by
    rw [show P.coeff P.natDegree = 1 from hm, norm_one]
    exact lt_irrefl _
  have he : P.natDegree = n := le_antisymm hb (le_of_not_gt fun hlt => hn (hc _ hlt))
  rw [he] at hn
  exact ⟨he, hc, fun ht => hn ((reduction_product_small ultra u hu h0 P n hc).mp ht)⟩

theorem first_reduction_degree (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (s u : PowerSeries K) (P : Polynomial K) (hm : P.Monic)
    (h : s - PowerSeries.X = u * (P : PowerSeries K))
    (hu : ∀ i, ‖u.coeff i‖ ≤ 1) (h0 : ‖u.coeff 0‖ = 1)
    (hc : ∀ i < P.natDegree, ‖P.coeff i‖ < 1)
    (n : ℕ) (hl : ∀ i < n, ‖PowerSeries.coeff i (s - PowerSeries.X)‖ < 1)
    (hn : ¬ ‖PowerSeries.coeff n (s - PowerSeries.X)‖ < 1) :
    P.natDegree = n := by
  have hb : P.natDegree ≤ n := by
    by_contra! ht
    apply hn
    rw [h]
    exact (reduction_product_small ultra u hu h0 P n
      (fun i hi => hc i (hi.trans ht))).mpr (hc n ht)
  exact (distinguished_degree ultra s u P hm h hu h0 n hb hl).1

theorem distinguished_finite_lift {F : Type*} [Field F] [Algebra F K]
    [CompleteSpace K] [IsAlgClosed K]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (Q : Polynomial F) (hq : Q ≠ 0)
    (P : Polynomial K) (hp : P = Q.map (algebraMap F K)) (hm : P.Monic)
    (s u : PowerSeries K) (h : s - PowerSeries.X = u * (P : PowerSeries K))
    (hs : ∀ i, ‖s.coeff i‖ ≤ 1) (hu : ∀ i, ‖u.coeff i‖ ≤ 1)
    (h0 : ‖u.coeff 0‖ = 1) (n : ℕ) (hn : n ≠ 0) (hb : P.natDegree ≤ n)
    (hl : ∀ i < n, ‖PowerSeries.coeff i (s - PowerSeries.X)‖ < 1) :
    ∃ z : K, ‖z‖ < 1 ∧ P.IsRoot z ∧ HasSum (fun i : ℕ => s.coeff i * z ^ i) z ∧
      IsAlgebraic F z ∧ FiniteDimensional F (IntermediateField.adjoin F ({z} : Set K)) := by
  obtain ⟨he, hc, _⟩ := distinguished_degree ultra s u P hm h hu h0 n hb hl
  exact finite_preparation_fixed_point ultra Q hq P hp hm (he ▸ hn) (by rwa [he]) s u h
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hs)
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hu)

end Q484.Crystal
