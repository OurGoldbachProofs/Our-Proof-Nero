import Q484.Tensor.FixedLetters

namespace Q484.Tensor
open MvPolynomial

variable {I T R F K : Type*} [Fintype I] [CommRing R] [Field F] [NormedField K]

private theorem coupling_sum_le {J : Type*} (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (s : Finset J) (f : J → K) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j ∈ s, ‖f j‖ ≤ B) : ‖∑ j ∈ s, f j‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (ultra _ _).trans (max_le (hf j (Finset.mem_insert_self _ _))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk)))

private theorem coupling_mul_le (φ : R →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (A B : Matrix I I R) {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (ha : ∀ i j, ‖φ (A i j)‖ ≤ d) (hb : ∀ i j, ‖φ (B i j)‖ ≤ e) (i j : I) :
    ‖φ ((A * B) i j)‖ ≤ d * e := by
  rw [Matrix.mul_apply, map_sum]
  refine coupling_sum_le ultra _ _ (mul_nonneg hd he) fun k _ => ?_
  rw [map_mul, norm_mul]
  exact mul_le_mul (ha i k) (hb k j) (norm_nonneg _) hd

private theorem coupling_pow_le [DecidableEq I] (φ : R →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (A : Matrix I I R) {d : ℝ} (hd : 0 ≤ d)
    (ha : ∀ i j, ‖φ (A i j)‖ ≤ d) (n : ℕ) :
    ∀ i j, ‖φ ((A ^ n) i j)‖ ≤ d ^ n := by
  induction n with
  | zero =>
    intro i j
    by_cases h : i = j <;> simp [h]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact coupling_mul_le φ ultra _ _ (pow_nonneg hd n) hd ih ha

variable [Fintype T] [DecidableEq I]

theorem coupling_eval_bound (σ : F →+* K) (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (ff pp : Matrix I I F) (fc : T → Matrix I I F) (cut : ℕ) (h : T → F)
    {B P D H E : ℝ} (hB : 0 ≤ B) (hP : 0 ≤ P) (hD : 0 ≤ D) (hH : 0 ≤ H) (hE : 0 ≤ E)
    (hff : ∀ i j, ‖σ (ff i j)‖ ≤ B) (hpp : ∀ i j, ‖σ (pp i j)‖ ≤ P)
    (hfc : ∀ t i j, ‖σ (fc t i j)‖ ≤ D) (hh : ∀ t, ‖σ (h t)‖ ≤ H)
    (hfac : ∀ n : ℕ, n < cut → ‖σ ((n.factorial : F)⁻¹)‖ * (max P (H * D)) ^ n ≤ E)
    (i j : I) : ‖σ (eval h (couplingPolynomial ff pp fc cut i j))‖ ≤ B * E := by
  let φ : MvPolynomial T F →+* K := σ.comp (eval h)
  have hc (c : F) : φ (C c) = σ c := by simp [φ]
  have hx (t : T) : φ (X t) = σ (h t) := by simp [φ]
  let A : Matrix I I (MvPolynomial T F) :=
    pp.map C + ∑ t, (X t : MvPolynomial T F) •
      ((fc t).map C : Matrix I I (MvPolynomial T F))
  have ha : ∀ k l, ‖φ (A k l)‖ ≤ max P (H * D) := by
    intro k l
    simp only [A, Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply, map_add, map_sum, hc]
    refine (ultra _ _).trans (max_le_max (hpp k l) ?_)
    refine coupling_sum_le ultra _ _ (mul_nonneg hH hD) fun t _ => ?_
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, hc, hx, norm_mul]
    exact mul_le_mul (hh t) (hfc t k l) (norm_nonneg _) hH
  unfold couplingPolynomial
  refine coupling_mul_le φ ultra _ _ hB hE ?_ ?_ i j
  · intro k l
    simpa only [Matrix.map_apply, hc] using hff k l
  · intro k l
    rw [Matrix.sum_apply, map_sum]
    refine coupling_sum_le ultra _ _ hE fun n hn => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, hc, norm_mul]
    refine le_trans ?_ (hfac n (Finset.mem_range.mp hn))
    exact mul_le_mul_of_nonneg_left
      (coupling_pow_le φ ultra A (hP.trans (le_max_left _ _)) ha n k l) (norm_nonneg _)

theorem coupling_eval_uniform (σ : F →+* K) (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (ff pp : Matrix I I F) (fc : T → Matrix I I F) (cut : ℕ) (h : T → F)
    {B P D H E : ℝ} (hB : 0 ≤ B) (hP : 0 ≤ P) (hD : 0 ≤ D) (hH : 0 ≤ H) (hE : 0 ≤ E)
    (hff : ∀ i j, ‖σ (ff i j)‖ ≤ B) (hpp : ∀ i j, ‖σ (pp i j)‖ ≤ P)
    (hfc : ∀ t i j, ‖σ (fc t i j)‖ ≤ D) (hh : ∀ t, ‖σ (h t)‖ ≤ H)
    (hfac : ∀ n : ℕ, n < cut → ‖σ ((n.factorial : F)⁻¹)‖ ≤ E)
    (i j : I) : ‖σ (eval h (couplingPolynomial ff pp fc cut i j))‖ ≤
      B * (E * (max 1 (max P (H * D))) ^ (cut - 1)) := by
  have h1 : (1 : ℝ) ≤ max 1 (max P (H * D)) := le_max_left _ _
  have h0 : 0 ≤ max P (H * D) := hP.trans (le_max_left _ _)
  refine coupling_eval_bound σ ultra ff pp fc cut h hB hP hD hH
    (mul_nonneg hE (pow_nonneg (zero_le_one.trans h1) _)) hff hpp hfc hh ?_ i j
  intro n hn
  refine mul_le_mul (hfac n hn) ?_ (pow_nonneg h0 _) hE
  exact (pow_le_pow_left₀ h0 (le_max_right 1 _) n).trans
    (pow_le_pow_right₀ h1 (by omega))

end Q484.Tensor
