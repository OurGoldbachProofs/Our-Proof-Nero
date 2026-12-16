import Q484.Signed.SigmaGerm
import Q484.Signed.SigmaLocalScale

namespace Q484.Signed.SigmaGermValue
open PowerSeries

variable {K : Type*} [NormedField K] [CompleteSpace K] {F G : LaurentSeries K}
  {z a b : K}

private theorem raiseDenom {n : ℕ} {u : PowerSeries K}
    (he : algebraMap (PowerSeries K) (LaurentSeries K) (X^n) * F =
      algebraMap (PowerSeries K) (LaurentSeries K) u)
    (hv : SeriesValue z u (z^n*a)) (m : ℕ) :
    algebraMap (PowerSeries K) (LaurentSeries K) (X^(m+n)) * F =
      algebraMap (PowerSeries K) (LaurentSeries K) (X^m*u) ∧
    SeriesValue z (X^m*u) (z^(m+n)*a) := by
  constructor
  · rw [pow_add, map_mul, mul_assoc, he, map_mul]
  · rw [pow_add, mul_assoc]
    exact (SeriesValue.X_pow z m).mul hv

theorem unique (ha : SigmaGermValue F z a) (hb : SigmaGermValue F z b)
    (hz : z ≠ 0) : a = b := by
  obtain ⟨n,u,he,hv⟩ := ha
  obtain ⟨m,v,hf,hw⟩ := hb
  obtain ⟨h1,h2⟩ := raiseDenom he hv m
  obtain ⟨h3,h4⟩ := raiseDenom hf hw n
  rw [Nat.add_comm n m] at h3 h4
  exact mul_left_cancel₀ (pow_ne_zero _ hz) (h2.unique_of_eq h4
    (IsFractionRing.injective (PowerSeries K) (LaurentSeries K) (h1.symm.trans h3)))

theorem add (ha : SigmaGermValue F z a) (hb : SigmaGermValue G z b) :
    SigmaGermValue (F+G) z (a+b) := by
  obtain ⟨n,u,he,hv⟩ := ha
  obtain ⟨m,v,hf,hw⟩ := hb
  obtain ⟨h1,h2⟩ := raiseDenom he hv m
  obtain ⟨h3,h4⟩ := raiseDenom hf hw n
  rw [Nat.add_comm n m] at h3 h4
  refine ⟨m+n,X^m*u + X^n*v, ?_, ?_⟩
  · rw [mul_add,h1,h3,map_add]
  · rw [mul_add]
    exact h2.add h4

theorem mul (ha : SigmaGermValue F z a) (hb : SigmaGermValue G z b) :
    SigmaGermValue (F*G) z (a*b) := by
  obtain ⟨n,u,he,hv⟩ := ha
  obtain ⟨m,v,hf,hw⟩ := hb
  refine ⟨n+m,u*v,?_,?_⟩
  · rw [pow_add,map_mul,map_mul,← he,← hf]
    ring
  · rw [pow_add,mul_mul_mul_comm]
    exact hv.mul hw

theorem scale (c : Kˣ) (ha : SigmaGermValue F ((c : K)*z) a) :
    SigmaGermValue (sigmaLaurentScale c F) z a := by
  obtain ⟨n,u,he,hv⟩ := ha
  have hr : SeriesValue z (rescale (c : K) u) (((c : K)*z)^n*a) := by
    unfold SeriesValue at hv ⊢
    simpa only [coeff_rescale, mul_pow, mul_assoc, mul_left_comm, mul_comm] using hv
  refine ⟨n,C (((c : K)^n)⁻¹) * rescale (c : K) u,?_,?_⟩
  · have ht := congrArg (sigmaLaurentScale c) he
    rw [map_mul,sigmaLaurentScale_series,sigmaLaurentScale_series,
      map_pow (rescale (c : K)),rescale_X,mul_pow,← map_pow] at ht
    rw [map_mul,← ht,← mul_assoc,← map_mul,← mul_assoc,← map_mul,
      inv_mul_cancel₀ (pow_ne_zero n c.ne_zero),map_one,one_mul]
  · have h := (SeriesValue.const z (((c : K)^n)⁻¹)).mul hr
    rwa [mul_pow,mul_assoc,inv_mul_cancel_left₀ (pow_ne_zero n c.ne_zero)] at h

end Q484.Signed.SigmaGermValue
