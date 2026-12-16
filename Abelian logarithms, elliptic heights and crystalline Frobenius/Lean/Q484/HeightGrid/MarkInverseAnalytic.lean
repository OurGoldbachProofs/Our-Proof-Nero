import Q484.HeightGrid.MarkInverseRegroup
namespace Q484.HeightGrid
variable {K : Type} [NormedField K] {L : ℕ}

noncomputable def xiSummand (a : Fin (L+1) → K) (x c : K)
    (n : ℕ) (w : Fin n → Fin (L+1)) : K :=
  -(∏ j, a (w j)) * (c^(n+1) * x^(∑ j, (w j).val))

theorem xiSummand_norm (a : Fin (L+1) → K) (x c : K)
    {r s B : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hb : s ≤ B)
    (hx : ‖x‖ ≤ r * (1/2)) (hc : ‖c‖ ≤ s * (1/2))
    (ha : ∀ j, ‖a j‖ * (s * r^j.val) ≤ 1)
    (n : ℕ) (w : Fin n → Fin (L+1)) :
    ‖xiSummand a x c n w‖ ≤ B * (1/2:ℝ)^(xiOrder w) := by
  have hp := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun j _ => show 0 ≤ ‖a (w j)‖ * (s * r^(w j).val) by positivity)
    (fun j _ => ha (w j))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, one_pow] at hp
  rw [xiSummand, norm_mul, norm_neg, norm_prod, norm_mul, norm_pow, norm_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc _)
    (pow_le_pow_left₀ (norm_nonneg _) hx _) (by positivity) (by positivity)) (by positivity)).trans ?_
  have ht := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left hs hp).trans hb) (by positivity : 0 ≤ (1/2:ℝ)^xiOrder w)
  unfold xiOrder at *
  rw [mul_pow, mul_pow, pow_succ s]
  rw [pow_add (1/2:ℝ) (n+1)] at ht ⊢
  convert ht using 1 <;> ring

theorem xiSummand_sum [CompleteSpace K] [IsUltrametricDist K]
    (a : Fin (L+1) → K) (x c : K)
    {r s B : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hb : s ≤ B)
    (hx : ‖x‖ ≤ r * (1/2)) (hc : ‖c‖ ≤ s * (1/2)) (hne : c ≠ 0)
    (ha : ∀ j, ‖a j‖ * (s * r^j.val) ≤ 1) :
    HasSum (xiRegroup (xiSummand a x c)) ((∑ j, a j * x^j.val) - c⁻¹)⁻¹ := by
  have radius : ‖c * ∑ j, a j * x^j.val‖ < 1 := by
    rw [Finset.mul_sum]
    refine lt_of_le_of_lt ?_ (by norm_num : (1/2:ℝ) < 1)
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by norm_num)
    intro j _
    rw [norm_mul, norm_mul, norm_pow]
    have hx' : ‖x‖ ≤ r := by linarith
    refine (mul_le_mul hc (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hx' _) (norm_nonneg _)) (by positivity) (by positivity)).trans ?_
    linarith only [ha j]
  refine xiRegroup_hasSum _ (hs.trans hb) (xiSummand_norm a x c hr hs hb hx hc ha) ?_
  convert inverseLayer_sum (∑ j, a j * x^j.val) c hne radius using 1
  funext n
  have he : (∑ j, a j * x^j.val)^n = ∏ _i : Fin n, ∑ j, a j * x^j.val := by simp
  rw [he, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro w _
  rw [xiSummand, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

end Q484.HeightGrid
