import Q484.Spectral.GaussianLaurent

namespace Q484.Spectral
open Polynomial Finset

noncomputable def gaussianMass (p : GaussianInt[X]) : ℝ :=
  ∑ i ∈ p.support, ‖gaussianPlus (p.coeff i)‖

theorem gaussianMass_nonneg (p : GaussianInt[X]) : 0 ≤ gaussianMass p :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem gaussianReal_mass (d : ℕ) (p : GaussianInt[X]) :
    (∑ i ∈ gaussianSupport d p, |(gaussianRealCoeff d p i : ℝ)|) ≤ gaussianMass p := by
  unfold gaussianSupport gaussianMass
  rw [sum_image (by intro a _ b _ h; dsimp at h; omega)]
  refine sum_le_sum fun i _ => ?_
  rw [gaussianRealCoeff, sub_add_cancel, Int.toNat_natCast]
  have h := Complex.abs_re_le_norm (gaussianPlus (p.coeff i))
  have he : (gaussianPlus (p.coeff i)).re = ((p.coeff i).re : ℝ) := by
    change (((p.coeff i).re : ℂ) + (p.coeff i).im * Complex.I).re = _
    simp
  rwa [he] at h

theorem gaussianMass_partial (p : GaussianInt[X]) (s : Finset ℕ) :
    (∑ i ∈ s, ‖gaussianPlus (p.coeff i)‖) ≤ gaussianMass p := by
  unfold gaussianMass
  have he : (∑ i ∈ s ∩ p.support, ‖gaussianPlus (p.coeff i)‖) =
      ∑ i ∈ s, ‖gaussianPlus (p.coeff i)‖ := by
    refine sum_subset inter_subset_left ?_
    intro i hi hn
    have hz : p.coeff i = 0 := by
      by_contra h
      exact hn (mem_inter.mpr ⟨hi, mem_support_iff.mpr h⟩)
    simp [hz]
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => norm_nonneg _

theorem gaussianMass_sum {ι : Type*} (s : Finset ι) (p : ι → GaussianInt[X]) :
    gaussianMass (∑ i ∈ s, p i) ≤ ∑ i ∈ s, gaussianMass (p i) := by
  let t := (∑ i ∈ s, p i).support
  calc
    _ ≤ ∑ k ∈ t, ∑ i ∈ s, ‖gaussianPlus ((p i).coeff k)‖ := by
      unfold gaussianMass
      refine sum_le_sum fun k _ => ?_
      change ‖gaussianPlus (Polynomial.lcoeff GaussianInt k (∑ i ∈ s, p i))‖ ≤ _
      rw [map_sum, map_sum]
      exact norm_sum_le _ _
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun i _ => gaussianMass_partial _ _

theorem gaussianMass_term (a : GaussianInt) (n : ℕ) :
    gaussianMass (C a * X ^ n) ≤ ‖gaussianPlus a‖ := by
  unfold gaussianMass
  rw [sum_eq_single n]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hn
    have hz : (C a * X ^ n).coeff n = 0 := by
      by_contra h
      exact hn (mem_support_iff.mpr h)
    simp [hz]

theorem gaussianMass_mul (p q : GaussianInt[X]) :
    gaussianMass (p * q) ≤ gaussianMass p * gaussianMass q := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow, q.as_sum_support_C_mul_X_pow,
    sum_mul]
  conv_rhs => unfold gaussianMass
  rw [sum_mul]
  refine (gaussianMass_sum _ _).trans (sum_le_sum fun i _ => ?_)
  rw [mul_sum, mul_sum]
  refine (gaussianMass_sum _ _).trans (sum_le_sum fun j _ => ?_)
  rw [mul_mul_mul_comm, ← map_mul, ← pow_add, ← norm_mul, ← map_mul]
  exact gaussianMass_term _ _

theorem gaussianMass_one : gaussianMass 1 ≤ 1 := by
  simpa using gaussianMass_term 1 0

theorem gaussianMass_prod {ι : Type*} (s : Finset ι) (p : ι → GaussianInt[X])
    (B : ℝ) (hb : 0 ≤ B) (h : ∀ i, gaussianMass (p i) ≤ B) :
    gaussianMass (∏ i ∈ s, p i) ≤ B ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gaussianMass_one
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ']
    exact (gaussianMass_mul _ _).trans (mul_le_mul (h i) ih (gaussianMass_nonneg _) hb)

variable {ι α β : Type*} [Fintype ι]

theorem gaussianMass_matrix (A : Matrix α ι GaussianInt[X]) (B : Matrix ι β GaussianInt[X])
    (a b : ℝ) (ha : ∀ i j, gaussianMass (A i j) ≤ a)
    (hb : ∀ i j, gaussianMass (B i j) ≤ b) (i : α) (j : β) :
    gaussianMass ((A * B) i j) ≤ Fintype.card ι * (a * b) := by
  rw [Matrix.mul_apply]
  refine (gaussianMass_sum _ _).trans ?_
  have h (k : ι) : gaussianMass (A i k * B k j) ≤ a * b :=
    (gaussianMass_mul _ _).trans (mul_le_mul (ha i k) (hb k j)
      (gaussianMass_nonneg _) ((gaussianMass_nonneg _).trans (ha i k)))
  simpa using sum_le_sum (s := univ) fun k _ => h k

variable [DecidableEq ι]

theorem gaussianMass_chain (M : ℕ → Matrix ι ι GaussianInt[X]) (s : ℕ)
    (B : ℝ) (h : ∀ j < s, ∀ a b, gaussianMass (M j a b) ≤ B) (a b : ι) :
    gaussianMass (polynomialChain M s a b) ≤ ((Fintype.card ι : ℝ) * B) ^ s := by
  induction s generalizing a b with
  | zero =>
    rw [polynomialChain, Matrix.one_apply, pow_zero]
    split
    · exact gaussianMass_one
    · simp [gaussianMass]
  | succ s ih =>
    rw [polynomialChain, pow_succ', mul_assoc]
    exact gaussianMass_matrix _ _ _ _ (h s (Nat.lt_succ_self _))
      (ih fun j hj => h j (Nat.lt_succ_of_lt hj)) a b

theorem gaussianMass_tensor (M : ℕ → Matrix ι ι GaussianInt[X]) (s n d : ℕ)
    (L : Matrix α ι GaussianInt[X]) (R : Matrix ι β GaussianInt[X])
    (B : ℝ) (hb : 0 ≤ B) (h : ∀ j < s, ∀ a b, gaussianMass (M j a b) ≤ B)
    (hl : ∀ i j, gaussianMass (L i j) ≤ B) (hr : ∀ i j, gaussianMass (R i j) ≤ B)
    (u : Fin n → α) (v : Fin n → β) :
    let p := ∏ k, (L * polynomialChain M s * R) (u k) (v k)
    (∑ i ∈ gaussianSupport d p, |(gaussianRealCoeff d p i : ℝ)|) ≤
      (((Fintype.card ι : ℝ) * B) ^ (s + 2)) ^ n := by
  intro p
  refine (gaussianReal_mass d p).trans ?_
  have he := gaussianMass_matrix _ _ _ _
    (gaussianMass_matrix _ _ _ _ hl (gaussianMass_chain M s B h)) hr
  have hentry (k : Fin n) : gaussianMass ((L * polynomialChain M s * R) (u k) (v k)) ≤
      ((Fintype.card ι : ℝ) * B) ^ (s + 2) := by
    refine (he (u k) (v k)).trans (le_of_eq ?_)
    rw [pow_add]
    ring
  simpa [p] using gaussianMass_prod univ _ _ (by positivity) hentry

omit [DecidableEq ι] in
theorem gaussianMass_truncation (P : ι → GaussianInt[X]) (d m : ℕ) (B : ℝ)
    (h : ∀ j, (∑ i ∈ gaussianSupport d (P j),
      |(gaussianRealCoeff d (P j) i : ℝ)|) ≤ B) :
    Real.sqrt ((∑ j, (∑ i ∈ gaussianSupport d (P j),
      |(gaussianRealCoeff d (P j) i : ℝ)|) ^ 2) / (2 ^ (m + 1)) ^ 2) ≤
      Real.sqrt ((Fintype.card ι : ℝ) * B ^ 2 / (2 ^ (m + 1)) ^ 2) := by
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa using sum_le_sum (s := univ) fun j _ =>
    pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (h j) 2

end Q484.Spectral
