import Q484.Signed.SigmaNormal

namespace Q484.Signed
open PowerSeries

variable {K ι : Type*} [NormedField K] [IsUltrametricDist K]

noncomputable def sigmaNumerator (s : Finset ι) (l : K) (t : ι → K)
    (source : PowerSeries K) : PowerSeries K :=
  C (l ^ 2) * ∏ i ∈ s, (1 + X ^ 2 * (source - C (t i)))

private theorem num_sum_bound {J : Type*} (s : Finset J) (f : J → K)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ j ∈ s, ‖f j‖ ≤ r) : ‖∑ j ∈ s, f j‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

private def numBound (D : ℝ) (f : PowerSeries K) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ n, ‖coeff n f‖ ≤ A * D ^ n

private theorem numBound.mul {D : ℝ} (hd : 0 ≤ D) {f g : PowerSeries K}
    (hf : numBound D f) (hg : numBound D g) : numBound D (f * g) := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, hb, hg⟩ := hg
  refine ⟨a*b, by positivity, fun n => ?_⟩
  rw [coeff_mul]
  apply num_sum_bound _ _ (by positivity)
  intro p hp
  have he : p.1 + p.2 = n := by simpa using hp
  rw [norm_mul, ← he, pow_add, mul_mul_mul_comm a b]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) (by positivity)

omit [IsUltrametricDist K] in
private theorem numBound.add {D : ℝ} {f g : PowerSeries K}
    (hf : numBound D f) (hg : numBound D g) : numBound D (f + g) := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, hb, hg⟩ := hg
  refine ⟨a+b, by positivity, fun n => ?_⟩
  rw [map_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf n) (hg n))

omit [IsUltrametricDist K] in
private theorem numBound_const {D : ℝ} (hd : 0 ≤ D) (c : K) :
    numBound D (C c) := by
  refine ⟨‖c‖, norm_nonneg _, fun n => ?_⟩
  by_cases hn : n = 0
  · simp [hn]
  · rw [coeff_C, ite_eq_right (by omega), norm_zero]
    positivity

theorem sigma_numerator (s : Finset ι) (l : K) (t : ι → K)
    {source : PowerSeries K} {A B : ℝ} (hsource : sigmaEven source)
    (bs : ∀ n, ‖coeff n source‖ ≤ A * B ^ n) :
    sigmaEven (sigmaNumerator s l t source) ∧
    constantCoeff (sigmaNumerator s l t source) = l ^ 2 ∧
    ∃ C D : ℝ, 0 ≤ D ∧ ∀ n, ‖coeff n (sigmaNumerator s l t source)‖ ≤ C * D ^ n := by
  classical
  let D := |B| + 1
  have hd : 0 ≤ D := by unfold D; positivity
  have h1 : 1 ≤ D := by unfold D; simp
  have hb : numBound D source := by
    refine ⟨|A|, abs_nonneg _, fun n => ?_⟩
    apply (bs n).trans
    apply (le_abs_self _).trans
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (by unfold D; linarith) n)
      (abs_nonneg _)
  have hx : numBound D (X ^ 2 : PowerSeries K) := by
    refine ⟨1, zero_le_one, fun n => ?_⟩
    rw [coeff_X_pow, one_mul]
    split
    · rw [norm_one]
      exact one_le_pow₀ h1
    · rw [norm_zero]
      positivity
  have hc (c : K) : sigmaEven (C c) := by
    intro n hn
    rw [Nat.odd_iff] at hn
    rw [coeff_C, ite_eq_right (by omega)]
  have hX : sigmaEven (X ^ 2 : PowerSeries K) := by
    intro n hn
    rw [Nat.odd_iff] at hn
    rw [coeff_X_pow, ite_eq_right (by omega)]
  have hall : sigmaEven (sigmaNumerator s l t source) ∧
      numBound D (sigmaNumerator s l t source) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [sigmaNumerator, Finset.prod_empty, mul_one]
      exact ⟨hc (l^2), numBound_const hd (l^2)⟩
    | @insert i s hi ih =>
      have he : sigmaNumerator (insert i s) l t source =
          sigmaNumerator s l t source * (C 1 + X^2 * (source + C (-t i))) := by
        simp only [sigmaNumerator, Finset.prod_insert hi, map_neg, map_one, sub_eq_add_neg]
        ring
      have ha {f g : PowerSeries K} (hf : sigmaEven f) (hg : sigmaEven g) :
          sigmaEven (f + g) := by
        intro n hn
        rw [map_add, hf n hn, hg n hn, add_zero]
      rw [he]
      exact ⟨ih.1.mul (ha (hc 1) (hX.mul (ha hsource (hc _)))),
        numBound.mul hd ih.2 ((numBound_const hd 1).add
          (numBound.mul hd hx (hb.add (numBound_const hd _))))⟩
  obtain ⟨c, _, h⟩ := hall.2
  exact ⟨hall.1, by simp [sigmaNumerator], c, D, hd, h⟩

end Q484.Signed
