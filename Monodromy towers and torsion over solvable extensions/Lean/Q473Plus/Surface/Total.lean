import Q473Plus.Surface.CoordinateFormula
import Q473Plus.Surface.Imaginary

namespace Q473Plus.Surface
open QuadraticAlgebra
variable {p : ℕ} [Fact p.Prime] {D : ℤ_[p]}

theorem total_exponent (hp : 2 < p) (x v : QuadraticAlgebra ℤ_[p] D 0)
    (hx : x.norm = 1) (hv : IsUnit v.norm) (rel : x*v = star v)
    (hprincipal : ∃ u : QuadraticAlgebra ℤ_[p] D 0, IsUnit u ∧ x-1 = p*u)
    (L r h : ℕ) (hL : 2 ≤ L) (hr : 4*L ≤ r) (hh : 0 < h) :
    ((surfaceProduct D ((p : ℤ_[p])^L) p (x^(2^h)).re (x^(2^h)).im v.re v.im).toAddSubgroup.map
      (fourScale p (r*2^h))).relIndex (surfaceP D ((p : ℤ_[p])^L) v.re v.im).toAddSubgroup =
      p^(4*r*2^h-7*L+1+correction p L h) := by
  let n := 2^h-1
  have hpow : 1 < (2 : ℕ)^h := one_lt_pow₀ (by decide) hh.ne'
  have hn : n ≠ 0 := Nat.sub_ne_zero_of_lt hpow
  have bound : 4*L ≤ r*2^h := hr.trans (Nat.le_mul_of_pos_right r (by positivity))
  have e : x^(2^h)*v = x^n*star v := by
    rw [← rel,← mul_assoc,← pow_succ,show n+1 = 2^h by unfold n; omega]
  have hu : IsUnit (x^n).re := by
    obtain ⟨u,_,eu⟩ := hprincipal
    exact principal_real x ⟨u,eu⟩ n
  obtain ⟨d₁,d₂⟩ := principal_imaginary hp x hx hprincipal hn
  let T := min L (multiplicity p n+1)
  have hT : T ≤ L := min_le_left _ _
  have hc : 1 ≤ T := by unfold T; omega
  have d : (p : ℤ_[p])^T ∣ (x^n).im := (pow_dvd_pow _ (min_le_right _ _)).trans d₁
  have de : T=L ∨ (x^n).im ∣ (p : ℤ_[p])^T := by
    rcases le_total L (multiplicity p n+1) with a|a
    · exact Or.inl (min_eq_left a)
    · exact Or.inr (by unfold T; rw [min_eq_right a]; exact d₂)
  have result := coordinate_exponent (x^(2^h)) v (x^n) L (r*2^h) 1 T
    (by rw [map_pow,hx,one_pow]) hv e bound hc hT hu d de
  rw [pow_one] at result
  rw [result]
  congr 1
  rw [Nat.mul_assoc 4 r]
  unfold correction T n
  omega

end Q473Plus.Surface
