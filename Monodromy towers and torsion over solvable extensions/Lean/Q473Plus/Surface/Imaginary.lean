import Q473Plus.Surface.Quadratic

namespace Q473Plus.Surface
open QuadraticAlgebra
variable {p : ℕ} [Fact p.Prime] {D : ℤ_[p]}

theorem principal_imaginary (hp : 2 < p)
    (x : QuadraticAlgebra ℤ_[p] D 0)
    (normOne : x.norm = 1)
    (hx : ∃ u : QuadraticAlgebra ℤ_[p] D 0, IsUnit u ∧ x-1 = p*u)
    {n : ℕ} (hn : n ≠ 0) :
    (p : ℤ_[p])^(multiplicity p n+1) ∣ (x^n).im ∧
      (x^n).im ∣ (p : ℤ_[p])^(multiplicity p n+1) := by
  have hp' := (Fact.out : p.Prime)
  have h₂ : IsUnit (2 : ℤ_[p]) := by
    simpa using (unit_number (p := p) 2 (Nat.not_dvd_of_pos_of_lt (by decide) hp))
  have hj : ¬ p ∣ 2*n.divMaxPow p := by
    intro h
    rcases hp'.dvd_or_dvd h with h | h
    · exact Nat.not_dvd_of_pos_of_lt (by decide) hp h
    · exact Nat.not_dvd_divMaxPow hp'.one_lt hn h
  obtain ⟨u,hu,he⟩ := unit_lte (hp'.odd_of_ne_two (by omega))
    quadratic_lift quadratic_integer x hx hj (multiplicity p n)
  rw [mul_assoc,← Nat.padicValNat_def,Nat.divMaxPow_mul_pow_padicValNat,
    Nat.padicValNat_def,mul_comm 2 n,pow_mul] at he
  let y := x^n
  have hy : y.norm = 1 := by simp [y,normOne]
  have hs : y * star y = 1 := by rw [← algebraMap_norm_eq_mul_star,hy,map_one]
  have hyu : IsUnit (star y) := isUnit_iff_exists_inv.mpr ⟨y,by rw [mul_comm,hs]⟩
  let z := u * star y
  have hz : IsUnit z := hu.mul hyu
  have hdiff : y-star y = (p : QuadraticAlgebra ℤ_[p] D 0)^(multiplicity p n+1)*z := by
    unfold z
    rw [← mul_assoc,← he]
    change y-star y = (y^2-1)*star y
    rw [sub_mul,pow_two,mul_assoc,hs,mul_one,one_mul]
  have hcast : (p : QuadraticAlgebra ℤ_[p] D 0)^(multiplicity p n+1) =
      QuadraticAlgebra.C ((p : ℤ_[p])^(multiplicity p n+1)) := by
    rw [QuadraticAlgebra.C_pow,QuadraticAlgebra.C_natCast]
  rw [hcast] at hdiff
  constructor
  · have h := congrArg QuadraticAlgebra.im hdiff
    simp only [im_sub, im_star, im_mul, re_C, im_C, zero_mul, add_zero, sub_neg_eq_add] at h
    have h' : (p : ℤ_[p])^(multiplicity p n+1) ∣ 2*y.im := ⟨z.im,by rw [two_mul]; exact h⟩
    obtain ⟨e,he'⟩ := isUnit_iff_exists_inv.mp h₂
    have hmul := dvd_mul_of_dvd_left h' e
    rw [mul_right_comm,he',one_mul] at hmul
    exact hmul
  · obtain ⟨e,he'⟩ := isUnit_iff_exists_inv.mp hz
    have h := congrArg QuadraticAlgebra.re
      (show (y-star y)*e = QuadraticAlgebra.C ((p : ℤ_[p])^(multiplicity p n+1)) by
        rw [hdiff,mul_assoc,he',mul_one])
    simp only [re_mul,re_sub,im_sub,re_star,im_star,re_C,zero_mul,add_zero,sub_self,
      sub_neg_eq_add,mul_zero] at h
    change y.im ∣ _
    refine ⟨2*D*e.im,?_⟩
    rw [← h]
    ring

end Q473Plus.Surface
