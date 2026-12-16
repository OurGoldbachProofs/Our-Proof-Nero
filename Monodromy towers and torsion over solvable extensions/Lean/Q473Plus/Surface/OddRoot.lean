import Q473Plus.Surface.Quadratic

namespace Q473Plus.Surface
open QuadraticAlgebra
variable {p : ℕ} [Fact p.Prime] {D : ℤ_[p]}

theorem root_plus_unit (hp : 2 < p) {d : ℕ} (hd : Odd d)
    (y : QuadraticAlgebra ℤ_[p] D 0) (ey : y^d = 1) : IsUnit (y+1) := by
  have h := sub_dvd_pow_sub_pow y (-1) d
  rw [ey,hd.neg_one_pow,sub_neg_eq_add,sub_neg_eq_add,one_add_one_eq_two] at h
  have h₂ : IsUnit (2 : QuadraticAlgebra ℤ_[p] D 0) := by
    simpa using (quadratic_integer (D := D) 2 (Nat.not_dvd_of_pos_of_lt (by decide) hp))
  exact isUnit_of_dvd_unit h h₂

theorem root_real_unit (hp : 2 < p) {d : ℕ} (hd : Odd d)
    (y : QuadraticAlgebra ℤ_[p] D 0) (hy : y.norm = 1) (ey : y^d = 1) :
    IsUnit y.re := by
  have h := root_plus_unit hp hd (y^2) (by rw [← pow_mul,mul_comm,pow_mul,ey,one_pow])
  have e : y^2+1 = y * QuadraticAlgebra.C (2*y.re) := by
    have hs : y * star y = 1 := by rw [← algebraMap_norm_eq_mul_star,hy,map_one]
    have hc : QuadraticAlgebra.C (2*y.re) = y + star y := by
      apply QuadraticAlgebra.ext <;> simp only [re_C,im_C,re_add,im_add,re_star,im_star] <;> ring
    rw [hc,mul_add,hs,pow_two]
  rw [e] at h
  have t := isUnit_of_mul_isUnit_right h
  rw [QuadraticAlgebra.C_eq_algebraMap,isUnit_iff_norm_isUnit,QuadraticAlgebra.norm_algebraMap,pow_two] at t
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right t)

end Q473Plus.Surface
