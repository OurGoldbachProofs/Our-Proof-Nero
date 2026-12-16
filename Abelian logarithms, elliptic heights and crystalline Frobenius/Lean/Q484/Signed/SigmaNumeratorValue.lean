import Q484.Signed.SigmaProduct

namespace Q484.Signed
open PowerSeries

variable {K : Type*} [NormedField K] {z a b : K} {A B : PowerSeries K}

private theorem sigma_value_const (z a : K) : SeriesValue z (C a) a := by
  constructor
  · convert hasSum_single 0 (f := fun n : ℕ => coeff n (C a) * z ^ n)
      (by intro n hn; simp [coeff_C, hn, Ne.symm hn]) using 1
    simp
  · exact (hasSum_single 0 (by intro n hn; simp [coeff_C, hn, Ne.symm hn])).summable

private theorem sigma_value_sub (ha : SeriesValue z A a) (hb : SeriesValue z B b) :
    SeriesValue z (A - B) (a - b) := by
  constructor
  · simpa only [map_sub, sub_mul] using ha.1.sub hb.1
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (ha.2.add hb.2)
    intro n
    simp only [map_sub, sub_mul, Pi.add_apply]
    exact norm_sub_le _ _

variable [CompleteSpace K]

theorem sigma_numerator_value {ι : Type*} [Fintype ι] [Zero ι] [DecidableEq ι]
    (l : K) (x : ι → K) {source N : PowerSeries K} (hs : SeriesValue z source a)
    (hz : z ≠ 0)
    (hN : N = C (l ^ 2) * ∏ T ∈ (Finset.univ : Finset ι).erase 0,
      (1 + X ^ 2 * (source - C (x T)))) :
    SeriesValue z N ((l ^ 2 * ∏ T ∈ (Finset.univ : Finset ι).erase 0,
      ((z⁻¹) ^ 2 + a - x T)) * z ^ (2 * Fintype.card ι - 2)) := by
  have h1 : SeriesValue z 1 1 := by simpa using SeriesValue.X_pow z 0
  have ht (T : ι) : SeriesValue z (1 + X ^ 2 * (source - C (x T)))
      (((z⁻¹) ^ 2 + a - x T) * z ^ 2) := by
    have h := sigma_value_sub h1 ((SeriesValue.X_pow z 2).mul
      (sigma_value_sub (sigma_value_const z (x T)) hs))
    rw [← neg_sub source, mul_neg, sub_neg_eq_add] at h
    convert h using 1
    field_simp
    ring
  have hp (s : Finset ι) : SeriesValue z (∏ T ∈ s, (1 + X ^ 2 * (source - C (x T))))
      (∏ T ∈ s, (((z⁻¹) ^ 2 + a - x T) * z ^ 2)) := by
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact (ht i).mul ih
  have hm := (sigma_value_const z (l ^ 2)).mul (hp (Finset.univ.erase 0))
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem
      (Finset.mem_univ (0 : ι)), Finset.card_univ, ← pow_mul, Nat.mul_sub,
      Nat.mul_one, ← mul_assoc] at hm
  rwa [hN]

end Q484.Signed
