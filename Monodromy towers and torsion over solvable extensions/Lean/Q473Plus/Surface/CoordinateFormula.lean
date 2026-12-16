import Q473Plus.Surface.LocalFormula

namespace Q473Plus.Surface
open QuadraticAlgebra
variable {p : ℕ} [Fact p.Prime] {D : ℤ_[p]}

theorem coordinate_exponent (x v y : QuadraticAlgebra ℤ_[p] D 0)
    (L j C T : ℕ) (hx : x.norm = 1) (hv : IsUnit v.norm)
    (hy : x*v = y*star v) (hj : 4*L ≤ j)
    (hc : C ≤ T) (ht : T ≤ L)
    (realUnit : IsUnit y.re)
    (imagDiv : (p : ℤ_[p])^T ∣ y.im)
    (imagExact : T = L ∨ y.im ∣ (p : ℤ_[p])^T) :
    ((surfaceProduct D ((p : ℤ_[p])^L) ((p : ℤ_[p])^C) x.re x.im v.re v.im).toAddSubgroup.map
      (fourScale p j)).relIndex (surfaceP D ((p : ℤ_[p])^L) v.re v.im).toAddSubgroup =
      p^(4*j+(L+C+(L+T))-8*L) := by
  have e : x*v*v = y * QuadraticAlgebra.C v.norm := by
    rw [hy,mul_assoc,mul_comm (star v),← algebraMap_norm_eq_mul_star,algebraMap_eq]
  have re : (x.re*v.re+D*x.im*v.im)*v.re+D*(x.im*v.re+x.re*v.im)*v.im =
      y.re * v.norm := by
    have h := congrArg QuadraticAlgebra.re e
    simp at h
    linear_combination h
  have im : -(x.re*v.re+D*x.im*v.im)*v.im-(x.im*v.re+x.re*v.im)*v.re =
      y.im * (-v.norm) := by
    have h := congrArg QuadraticAlgebra.im e
    simp at h
    linear_combination -h
  apply surface_exponent D _ _ _ _ L j C T _ _ hj hc ht
  · rw [re]; exact realUnit.mul hv
  · rw [im]; exact dvd_mul_of_dvd_left imagDiv _
  · rw [im]
    rcases imagExact with h|h
    · exact Or.inl h
    · right
      simpa using mul_dvd_mul h (show -v.norm ∣ 1 from hv.neg.dvd)
  · simpa [norm_def,pow_two,mul_assoc] using hx
  · simpa [norm_def,pow_two,mul_assoc] using hv

end Q473Plus.Surface
