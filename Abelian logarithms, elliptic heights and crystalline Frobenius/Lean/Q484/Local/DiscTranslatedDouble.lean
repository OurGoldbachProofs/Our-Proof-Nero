import Q484.AddGauss.Series

namespace Q484.Local
open MvPolynomial
open scoped Classical

variable {l : ℕ} {F : Type} [NormedField F]

private def weighted (s : ℝ) (p : MvPolynomial (Fin l) F) (m : ℕ) :=
  ∀ d, ‖p.coeff d‖ * s ^ (∑ i, d i) ≤ s ^ m

private theorem weightedOne {s : ℝ} (hs : 0 < s) :
    weighted s (1 : MvPolynomial (Fin l) F) 0 := by
  intro d
  by_cases h : d = 0
  · subst d; simp
  · simp [coeff_one, h, Ne.symm h]

private theorem weightedMul (ultra : ∀ a b : F, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    {s : ℝ} (hs : 0 < s) {p q : MvPolynomial (Fin l) F} {m n : ℕ}
    (hp : weighted s p m) (hq : weighted s q n) : weighted s (p*q) (m+n) := by
  intro d
  rw [MvPolynomial.coeff_mul, ← le_div_iff₀ (by positivity)]
  suffices ∀ t : Finset ((Fin l →₀ ℕ) × (Fin l →₀ ℕ)), t ⊆ Finset.HasAntidiagonal.antidiagonal d →
      ‖∑ u ∈ t, p.coeff u.1 * q.coeff u.2‖ ≤ s^(m+n) / s^(∑ i, d i) from
    this _ (Finset.Subset.refl _)
  intro t
  induction t using Finset.induction_on with
  | empty => intro _; rw [Finset.sum_empty, norm_zero]; positivity
  | @insert u t hu ih =>
    intro sub
    rw [Finset.sum_insert hu]
    refine (ultra _ _).trans (max_le ?_ (ih ((Finset.subset_insert _ _).trans sub)))
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp (sub (Finset.mem_insert_self _ _))
    rw [le_div_iff₀ (by positivity), ← he, norm_mul, pow_add s m n]
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, pow_add]
    rw [mul_mul_mul_comm]
    exact mul_le_mul (hp _) (hq _) (by positivity) (by positivity)

theorem discTranslatedGauss (w : Fin l → F) (ultra : ∀ a b : F, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    {s : ℝ} (hs : 0 < s) (hw : ∀ i, ‖w i‖ ≤ s) (k j : Fin l → ℕ) :
    ‖(∏ i, (X i + C (w i)) ^ k i).coeff (Finsupp.equivFunOnFinite.symm j)‖ *
      s ^ (∑ i, j i) ≤ s ^ (∑ i, k i) := by
  have one (i : Fin l) : weighted s (X i + C (w i)) 1 := by
    intro d
    change ‖(X i : MvPolynomial (Fin l) F).coeff d + (C (w i) : MvPolynomial (Fin l) F).coeff d‖ * s ^ (∑ j, d j) ≤ s ^ 1
    rw [pow_one]
    apply (mul_le_mul_of_nonneg_right (ultra _ _) (pow_nonneg hs.le _)).trans
    rw [max_mul_of_nonneg _ _ (by positivity)]
    apply max_le
    · rw [coeff_X]
      split
      · next h => subst d; simp [Finsupp.single_apply]
      · simp [hs.le]
    · rw [coeff_C]
      split
      · next h => subst d; simpa using hw i
      · simp [hs.le]
  have powers (i : Fin l) (m : ℕ) : weighted s ((X i + C (w i)) ^ m) m := by
    induction m with
    | zero => rw [pow_zero]; exact weightedOne hs
    | succ m ih => rw [pow_succ]; exact weightedMul ultra hs ih (one i)
  have prod (t : Finset (Fin l)) :
      weighted s (∏ i ∈ t, (X i + C (w i)) ^ k i) (∑ i ∈ t, k i) := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact weightedOne hs
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact weightedMul ultra hs (powers i _) ih
  simpa using prod Finset.univ (Finsupp.equivFunOnFinite.symm j)

theorem discTranslatedDouble [CompleteSpace F] (w ξ : Fin l → F) (P : (Fin l → ℕ) → F)
    (ultra : ∀ a b : F, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    {r δ M : ℝ} (hr : 0 < r) (hrd : r < δ)
    (hw : ‖w‖ ≤ r) (hξ : ‖ξ‖ ≤ r)
    (hP : ∀ k, ‖P k‖ * δ ^ (∑ i, k i) ≤ M) :
    Summable (fun z : (Fin l → ℕ) × (Fin l → ℕ) =>
      P z.1 * (∏ i, (X i + C (w i)) ^ z.1 i).coeff (Finsupp.equivFunOnFinite.symm z.2) *
        ∏ i, ξ i ^ z.2 i) := by
  obtain ⟨s,hrs,hsd⟩ := exists_between hrd
  have hs := hr.trans hrs
  have hd := hr.trans hrd
  have hm : 0 ≤ M := (mul_nonneg (norm_nonneg _) (pow_nonneg hd.le _)).trans (hP 0)
  have hu := summable_mul_of_summable_norm
    (Q484.Readout.geometricJet_summable l (div_nonneg hs.le hd.le) ((div_lt_one hd).mpr hsd)).norm
    (Q484.Readout.geometricJet_summable l (div_nonneg hr.le hs.le) ((div_lt_one hs).mpr hrs)).norm
  apply Summable.of_norm_bounded (hu.mul_left M)
  rintro ⟨k,j⟩
  let c := (∏ i, (X i + C (w i)) ^ k i).coeff (Finsupp.equivFunOnFinite.symm j)
  have hc : ‖c‖ * s^(∑ i, j i) ≤ s^(∑ i, k i) :=
    discTranslatedGauss w ultra hs (fun i => (norm_le_pi_norm w i).trans (hw.trans hrs.le)) k j
  have hv : ‖∏ i, ξ i ^ j i‖ ≤ r^(∑ i, j i) := by
    rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm ξ i).trans hξ) _
  change ‖P k * c * ∏ i, ξ i ^ j i‖ ≤ M * ((s / δ)^(∑ i, k i) * (r / s)^(∑ i, j i))
  rw [norm_mul, norm_mul]
  calc
    _ ≤ M / δ^(∑ i, k i) * (s^(∑ i, k i) / s^(∑ i, j i)) * r^(∑ i, j i) :=
      mul_le_mul (mul_le_mul ((le_div_iff₀ (by positivity)).mpr (hP k))
        ((le_div_iff₀ (by positivity)).mpr hc) (norm_nonneg _)
        ((norm_nonneg _).trans ((le_div_iff₀ (by positivity)).mpr (hP k)))) hv
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [div_pow, div_pow]; ring

end Q484.Local

