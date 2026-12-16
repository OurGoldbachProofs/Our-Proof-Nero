import Q484.Signed.SigmaNumerator

namespace Q484.Signed
open PowerSeries

variable {K U ι : Type*} [NormedField K] [Field U] [Algebra K U]

theorem sigma_den_origin_finset (F : U →ₐ[K] LaurentSeries K)
    (x : U) (source : PowerSeries K)
    (hx : algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * F x =
      algebraMap (PowerSeries K) (LaurentSeries K) (1 + X^2 * source))
    (s : Finset ι) (l : K) (t : ι → K) :
    algebraMap (PowerSeries K) (LaurentSeries K) (X^(2*s.card)) *
      F (algebraMap K U l ^ 2 * ∏ i ∈ s, (x - algebraMap K U (t i))) =
      algebraMap (PowerSeries K) (LaurentSeries K) (sigmaNumerator s l t source) := by
  have hc (a : K) : algebraMap (PowerSeries K) (LaurentSeries K) (C a) =
      algebraMap K (LaurentSeries K) a := by
    change ((C a : PowerSeries K) : LaurentSeries K) = _
    ext j
    rw [PowerSeries.coeff_coe, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    by_cases hj : j = 0
    · subst j
      simp
    · rw [HahnSeries.coeff_single_of_ne (by omega)]
      split_ifs
      · rfl
      · simp [PowerSeries.coeff_C, hj]
  have hf (i : ι) :
      algebraMap (PowerSeries K) (LaurentSeries K) (1 + X^2 * (source - C (t i))) =
      algebraMap (PowerSeries K) (LaurentSeries K) (X^2) *
        F (x - algebraMap K U (t i)) := by
    rw [map_sub F, F.commutes, mul_sub _ (F x), hx, ← hc, ← map_mul, ← map_sub]
    congr 1
    ring
  unfold sigmaNumerator
  rw [map_mul F, map_pow F, F.commutes, map_prod F, map_mul, hc, map_pow, map_prod]
  simp only [hf, Finset.prod_mul_distrib, Finset.prod_const, pow_mul, map_pow]
  ring

theorem sigma_den_origin [Zero ι] [Fintype ι] [DecidableEq ι]
    (F : U →ₐ[K] LaurentSeries K) (x den : U) (l : K) (t : ι → K)
    (source N : PowerSeries K)
    (hx : algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * F x =
      algebraMap (PowerSeries K) (LaurentSeries K) (1 + X^2 * source))
    (hden : den = algebraMap K U l ^ 2 *
      ∏ i ∈ (Finset.univ : Finset ι).erase 0, (x - algebraMap K U (t i)))
    (hN : N = sigmaNumerator (Finset.univ.erase 0) l t source) :
    algebraMap (PowerSeries K) (LaurentSeries K) (X^(2 * Fintype.card ι - 2)) * F den =
      algebraMap (PowerSeries K) (LaurentSeries K) N := by
  rw [hden,hN]
  have he : 2 * Fintype.card ι - 2 = 2 * ((Finset.univ : Finset ι).erase 0).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  rw [he]
  exact sigma_den_origin_finset F x source hx _ l t

end Q484.Signed

