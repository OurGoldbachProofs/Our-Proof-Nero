import Q484.Signed.CMSumGerm
import Q484.Signed.CMSumChart
import Q484.Signed.SigmaRaySum

namespace Q484.Signed
open Filter Topology PowerSeries Q484.Crystal

variable {K : Type*} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]

set_option maxHeartbeats 1800000 in
theorem cm_sum_actual (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) [E.IsElliptic] (h1 : E.a₁ = 0) (h3 : E.a₃ = 0)
    {v : PowerSeries K} (d : SigmaFormalChart E v) {ι : Type*} [Finite ι]
    (P : ι → E.toAffine.Point) (q : ι → K)
    (n : ℕ) (hn : 0 < n)
    (pts : ∀ m : ℕ, 0 < m → n ∣ m → ∀ i, d.atPoint ((m : K)*q i) (m • P i)) :
    ∃ N : ℕ, 0 < N ∧ n ∣ N ∧ ∀ m : ℕ, 0 < m → N ∣ m →
      ∀ i j, q i + q j ≠ 0 → d.atPoint ((m : K)*(q i+q j)) (m • (P i + P j)) := by
  have nz (i : ι) : q i ≠ 0 := by
    intro h
    have hi := pts n hn dvd_rfl i
    rw [h,mul_zero] at hi
    obtain ⟨a,b,_,hb,nb,_⟩ := hi
    have e := hb.1.unique (hasSum_single 0 (f := fun k : ℕ => coeff k d.w * (0 : K)^k)
      (by intro k hk; rw [zero_pow hk,mul_zero]))
    exact nb (by simpa only [pow_zero,mul_one,coeff_zero_eq_constantCoeff,d.zero_w] using e)
  refine cm_sum_chart p d P q n hn pts ?_
  intro i j ne hsum
  let a := Units.mk0 (q i) (nz i)
  let b := Units.mk0 (q j) (nz j)
  have ab : a ≠ b := fun he => ne (congrArg Units.val he)
  obtain ⟨ox,oy,_,hx,ht,_⟩ := sigmaCanonical_spec h1 h3 d
  exact cm_sum_germ p E h1 h3 d
    (sigmaCanonical h1 h3 d 0 (traceGenericX E.toAffine))
    (sigmaCanonical h1 h3 d 0 (traceGenericY E.toAffine))
    ox oy hx ht a b (Units.mk0 _ hsum) ab (sigma_ray_add h1 h3 d a b ne hsum).2

end Q484.Signed
