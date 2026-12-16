import Q484.Local.DiscOrder
import Q484.Local.DiscIntegral
import Q484.AddGauss.Series

namespace Q484.Local
open MvPolynomial

private theorem discDoubleEstimate {s δ r M t : ℝ} {k j a : ℕ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hd : 0 < δ) (hr : 0 < r)
    (ht : 0 ≤ t) (hM : t * δ ^ k ≤ M) (hk : k ≤ j + a) :
    t * r ^ a ≤ M / s ^ j * ((s / δ) ^ k * (r / s) ^ a) := by
  calc
    _ = t * δ ^ k / s ^ j * ((s ^ (j+a) / δ ^ k) * (r / s) ^ a) := by
      rw [pow_add, div_pow]
      field_simp
    _ ≤ M / s ^ j * ((s ^ k / δ ^ k) * (r / s) ^ a) := by
      have hm := (mul_nonneg ht (pow_nonneg hd.le k)).trans hM
      have he := pow_le_pow_of_le_one hs.le hs1 hk
      exact mul_le_mul (div_le_div_of_nonneg_right hM (by positivity))
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he (by positivity))
          (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [div_pow s δ]

theorem discDouble {n l : ℕ} {F : Type} [NormedField F] [CompleteSpace F]
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (x : F) (v : Fin n → F)
    (P : (Fin l → ℕ) → F) (j : Fin l → ℕ)
    (ultra : ∀ a b : F, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    {δ r M : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (hr : 0 < r) (hrd : r < δ)
    (hx : ‖x‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ r)
    (hp : ∀ k, ‖P k‖ * δ ^ (∑ i, k i) ≤ M) :
    Summable (fun z : (Fin l → ℕ) × (Fin n → ℕ) =>
      P z.1 * (∏ i, discAtIdentity h x v i ^ z.1 i).coeff (discIndex j z.2) *
        ∏ u, v u ^ z.2 u) := by
  obtain ⟨s,hrs,hsd⟩ := exists_between hrd
  have hs := hr.trans hrs
  have hm := (mul_nonneg (norm_nonneg _) (pow_nonneg hd.le _)).trans (hp 0)
  have hsum := summable_mul_of_summable_norm
    (Q484.Readout.geometricJet_summable l (div_nonneg hs.le hd.le) ((div_lt_one hd).mpr hsd)).norm
    (Q484.Readout.geometricJet_summable n (div_nonneg hr.le hs.le) ((div_lt_one hs).mpr hrs)).norm
  apply Summable.of_norm_bounded (hsum.mul_left (M / s ^ (∑ i, j i)))
  rintro ⟨k,a⟩
  change ‖P k * (∏ i, discAtIdentity h x v i ^ k i).coeff (discIndex j a) *
    ∏ u, v u ^ a u‖ ≤ M / s ^ (∑ i, j i) * ((s / δ) ^ (∑ i, k i) * (r / s) ^ (∑ u, a u))
  by_cases hk : (∑ i, j i) + (∑ u, a u) < ∑ i, k i
  · rw [discOrder h x v k j a hk, mul_zero, zero_mul, norm_zero]
    positivity
  have hcoeff := discIntegral h x v hx (fun i => (hv i).trans (hrd.le.trans hd1))
    ultra k (discIndex j a)
  have hmprod : ‖∏ u, v u ^ a u‖ ≤ r ^ (∑ u, a u) := by
    rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun u _ => ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hv u) _
  rw [norm_mul, norm_mul]
  exact (mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) hcoeff) hmprod
    (norm_nonneg _) (norm_nonneg _)).trans
      (discDoubleEstimate hs (hsd.le.trans hd1) hd hr (norm_nonneg _) (hp k) (le_of_not_gt hk))

end Q484.Local
