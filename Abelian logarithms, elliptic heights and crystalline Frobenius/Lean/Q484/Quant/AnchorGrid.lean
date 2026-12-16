import Q484.Criterion.FiniteAnchor
import Q484.Quant.Integral

namespace Q484.Quant
open MvPolynomial

theorem anchor_padic_inv (p : ℕ) [Fact p.Prime] {z : ℤ} (hz : z ≠ 0) :
    (padicNorm p (z : ℚ) : ℝ)⁻¹ ≤ |(z : ℝ)| := by
  have he : padicNorm p (z : ℚ) = (p : ℚ) ^ (-(padicValInt p z : ℤ)) := by
    rw [padicNorm.eq_zpow_of_ne_zero (by exact_mod_cast hz), padicValRat.of_int]
  have hd : ((p ^ padicValInt p z : ℕ) : ℤ) ∣ z :=
    padicNorm.dvd_iff_norm_le.mpr he.le
  have habs : ((p ^ padicValInt p z : ℕ) : ℤ) ∣ |z| := by
    rcases le_total 0 z with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      exact dvd_neg.mpr hd
  have hb := Int.le_of_dvd (abs_pos.mpr hz) habs
  rw [he, zpow_neg, zpow_natCast, Rat.cast_inv, inv_inv]
  exact_mod_cast hb

variable {ι : Type*} [Fintype ι]

theorem anchorGrid_bound (f : MvPolynomial ι ℤ) {r : ℕ} (hr : f.totalDegree ≤ r)
    (a : ι → ℕ) (ha : ∀ i, a i ≤ r) :
    |((eval (fun i => (a i : ℤ)) f : ℤ) : ℝ)| ≤
      ((r : ℝ) + 1) ^ Fintype.card ι * (r : ℝ) ^ r * coeffHeight f := by
  classical
  have hh : 0 ≤ coeffHeight f := le_trans (by norm_num : (0 : ℝ) ≤ 2) (coeffHeight_min f)
  rw [MvPolynomial.eval_eq', Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ f.support, (r : ℝ) ^ r * coeffHeight f := by
      apply Finset.sum_le_sum
      intro m hm
      rw [Int.cast_mul, abs_mul, mul_comm]
      refine mul_le_mul ?_ (coeffHeight_bound f m) (abs_nonneg _) (by positivity)
      rw [Int.cast_prod, Finset.abs_prod]
      have hmr : (∑ i, m i) ≤ r := by
        refine le_trans ?_ ((le_totalDegree hm).trans hr)
        rw [Finsupp.sum_fintype]
        intros; rfl
      calc
        _ ≤ ∏ i, (r : ℝ) ^ m i := by
          refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
          intro i _
          simp only [Int.cast_pow, Int.cast_natCast, abs_pow, Nat.abs_cast]
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast ha i) _
        _ = (r : ℝ) ^ (∑ i, m i) := (Finset.prod_pow_eq_pow_sum ..)
        _ ≤ _ := by
          rcases r with _ | r
          · rw [Nat.eq_zero_of_le_zero hmr]
          · exact pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos r) hmr
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      have hc : (f.support.card : ℝ) ≤ ((r : ℝ) + 1) ^ Fintype.card ι :=
        by exact_mod_cast supportCardBound f hr
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hh

omit [Fintype ι] in
theorem anchorGrid_cast (f : MvPolynomial ι ℤ) (a : ι → ℕ) :
    eval (fun i => (a i : ℂ)) (MvPolynomial.map (algebraMap ℤ ℂ) f) =
      ((eval (fun i => (a i : ℤ)) f : ℤ) : ℂ) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g ih jh => simp only [map_add, ih, jh, Int.cast_add]
  | mul_X f i ih => simp only [map_mul, map_X, eval_X, ih, Int.cast_mul, Int.cast_natCast]

/-- The same grid point works simultaneously at every finite prime. -/
theorem anchorGrid (f : MvPolynomial ι ℤ) {r : ℕ} (hr : f.totalDegree ≤ r)
    (hf : f ≠ 0) :
    ∃ a : ι → ℕ, (∀ i, a i ≤ r) ∧ eval (fun i => (a i : ℤ)) f ≠ 0 ∧
      1 ≤ ‖eval (fun i => (a i : ℂ)) (MvPolynomial.map (algebraMap ℤ ℂ) f)‖ ∧
      ∀ p : ℕ, p.Prime →
        (padicNorm p ((eval (fun i => (a i : ℤ)) f : ℤ) : ℚ) : ℝ)⁻¹ ≤
          ((r : ℝ) + 1) ^ Fintype.card ι * (r : ℝ) ^ r * coeffHeight f := by
  have hi := FaithfulSMul.algebraMap_injective ℤ ℂ
  have hg : MvPolynomial.map (algebraMap ℤ ℂ) f ≠ 0 :=
    fun h => hf (MvPolynomial.map_injective _ hi (h.trans (map_zero _).symm))
  obtain ⟨a, ha, hn⟩ := Criterion.finiteAnchor _ r
    (by unfold totalDegree; rw [support_map_of_injective f hi]; exact hr) hg
  rw [anchorGrid_cast] at hn
  have hz : eval (fun i => (a i : ℤ)) f ≠ 0 := by exact_mod_cast hn
  refine ⟨a, ha, hz, ?_, fun p hp => ?_⟩
  · rw [anchorGrid_cast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hz
  · let _ : Fact p.Prime := ⟨hp⟩
    exact (anchor_padic_inv p hz).trans (anchorGrid_bound f hr a ha)

noncomputable def integerAnchorSet (ι : Type*) [Fintype ι] (r : ℕ) : Finset (ι → ℤ) := by
  classical
  exact Finset.univ.image (fun a : ι → Fin (r+1) => fun i => ((a i).val : ℤ))

omit [Fintype ι] in
theorem intAnchor_cast (f : MvPolynomial ι ℤ) (a : ι → ℤ) :
    aeval (fun i => (a i : ℂ)) (MvPolynomial.map (algebraMap ℤ ℚ) f) =
      ((eval a f : ℤ) : ℂ) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g ih jh => simp only [map_add, ih, jh, Int.cast_add]
  | mul_X f i ih => simp only [map_mul, map_X, aeval_X, eval_X, ih, Int.cast_mul]

theorem finiteIntegerAnchor (f : MvPolynomial ι ℤ) {r : ℕ} (hr : f.totalDegree ≤ r)
    (hf : f ≠ 0) :
    ∃ a ∈ integerAnchorSet ι r, eval a f ≠ 0 ∧
      1 ≤ ‖aeval (fun i => (a i : ℂ)) (MvPolynomial.map (algebraMap ℤ ℚ) f)‖ ∧
      ∀ p : ℕ, p.Prime → (padicNorm p ((eval a f : ℤ) : ℚ) : ℝ)⁻¹ ≤
        ((r : ℝ) + 1) ^ Fintype.card ι * (r : ℝ) ^ r * coeffHeight f := by
  classical
  obtain ⟨a, ha, hz, hc, hp⟩ := anchorGrid f hr hf
  refine ⟨fun i => (a i : ℤ), ?_, hz, ?_, hp⟩
  · exact Finset.mem_image.mpr ⟨fun i => ⟨a i, Nat.lt_succ_of_le (ha i)⟩,
      Finset.mem_univ _, rfl⟩
  · rw [intAnchor_cast]
    rwa [anchorGrid_cast] at hc

end Q484.Quant
