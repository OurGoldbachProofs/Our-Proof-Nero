import Q473Plus.Surface.UnitLTE

namespace Q473Plus.Surface
open QuadraticAlgebra
variable {p : ℕ} [Fact p.Prime] {D : ℤ_[p]}

theorem unit_residue (x : ℤ_[p]) : IsUnit x ↔ PadicInt.toZMod x ≠ 0 := by
  rw [Ne,← RingHom.mem_ker,PadicInt.ker_toZMod]
  change IsUnit x ↔ ¬ ¬ IsUnit x
  simp

theorem unit_number (n : ℕ) (h : ¬ p ∣ n) : IsUnit (n : ℤ_[p]) := by
  rw [unit_residue,map_natCast,Ne,ZMod.natCast_eq_zero_iff]
  exact h

theorem quadratic_lift (x y : QuadraticAlgebra ℤ_[p] D 0)
    (h : (p : QuadraticAlgebra ℤ_[p] D 0) ∣ x-y)
    (hy : IsUnit y) : IsUnit x := by
  rw [isUnit_iff_norm_isUnit,unit_residue] at hy ⊢
  obtain ⟨z,hz⟩ := h
  rw [show x = y + p*z by linear_combination hz]
  simpa [norm_def,re_natCast,im_natCast] using hy

theorem quadratic_integer (n : ℕ) (h : ¬ p ∣ n) :
    IsUnit (n : QuadraticAlgebra ℤ_[p] D 0) := by
  rw [isUnit_iff_norm_isUnit,QuadraticAlgebra.norm_natCast]
  exact (unit_number n h).pow _

theorem principal_real (x : QuadraticAlgebra ℤ_[p] D 0)
    (h : (p : QuadraticAlgebra ℤ_[p] D 0) ∣ x-1) (n : ℕ) : IsUnit (x^n).re := by
  obtain ⟨z,hz⟩ := (show (p : QuadraticAlgebra ℤ_[p] D 0) ∣ x^n-1 by
    simpa using (h.trans (sub_dvd_pow_sub_pow x 1 n)))
  have e := congrArg QuadraticAlgebra.re hz
  simp [re_natCast,im_natCast,re_one] at e
  rw [unit_residue]
  have H := congrArg PadicInt.toZMod e
  simp at H
  rw [sub_eq_zero.mp H]
  exact one_ne_zero

theorem quad_principal_exists (hp : 2 < p) (hD : IsUnit D) :
    ∃ x : QuadraticAlgebra ℤ_[p] D 0, x.norm = 1 ∧
      x * (⟨1,-p⟩ : QuadraticAlgebra ℤ_[p] D 0) = ⟨1,p⟩ ∧
      ∃ u : QuadraticAlgebra ℤ_[p] D 0, IsUnit u ∧ x-1 = p*u := by
  let v : QuadraticAlgebra ℤ_[p] D 0 := ⟨1,-p⟩
  have hv : IsUnit v := by
    rw [isUnit_iff_norm_isUnit,unit_residue]
    simp [v,norm_def]
  have hω : IsUnit (⟨0,2⟩ : QuadraticAlgebra ℤ_[p] D 0) := by
    have h₂ : IsUnit (2 : ℤ_[p]) := by
      simpa using (unit_number (p := p) 2 (Nat.not_dvd_of_pos_of_lt (by decide) hp))
    rw [isUnit_iff_norm_isUnit]
    simpa [norm_def] using ((hD.mul h₂).mul h₂).neg
  obtain ⟨e,he⟩ := isUnit_iff_exists_inv.mp hv
  have h₁ : star v * e * v = star v := by rw [mul_assoc,mul_comm e v,he,mul_one]
  refine ⟨star v * e,?_,?_,(⟨0,2⟩ : QuadraticAlgebra ℤ_[p] D 0) * e,
    hω.mul (isUnit_iff_exists_inv.mpr ⟨v,mul_comm e v |>.trans he⟩),?_⟩
  · have h := congrArg QuadraticAlgebra.norm he
    rw [map_mul,QuadraticAlgebra.norm_one] at h
    rw [map_mul,QuadraticAlgebra.norm_star,h]
  · change star v * e * v = _
    rw [h₁]
    ext <;> simp [v,re_star,im_star]
  · have h : star v-v = p*(⟨0,2⟩ : QuadraticAlgebra ℤ_[p] D 0) := by
      apply QuadraticAlgebra.ext
      · simp [v]
      · change -(-(p : ℤ_[p])) - (-p) =
          (p : ℤ_[p])*2 + 0*0 + 0*0*2
        ring
    rw [← mul_assoc,← h,sub_mul,he]

end Q473Plus.Surface
