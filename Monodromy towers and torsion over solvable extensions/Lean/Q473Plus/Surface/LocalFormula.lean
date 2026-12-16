import Q473Plus.Surface.LocalIndex
import Q473Plus.Surface.BracketRelative
import Q473Plus.Surface.Periods
import Q473Plus.Surface.Correction

namespace Q473Plus.Surface
variable {p : ℕ} [Fact p.Prime]

theorem surface_exponent (D a b v w : ℤ_[p]) (L j C T : ℕ)
    (hn : a^2-D*b^2=1) (hv : IsUnit (v^2-D*w^2)) (hj : 4*L ≤ j)
    (hc : C ≤ T) (ht : T ≤ L)
    (realUnit : IsUnit ((a*v+D*b*w)*v+D*(b*v+a*w)*w))
    (imagDiv : (p : ℤ_[p])^T ∣ -(a*v+D*b*w)*w-(b*v+a*w)*v)
    (imagExact : T = L ∨ -(a*v+D*b*w)*w-(b*v+a*w)*v ∣ (p : ℤ_[p])^T) :
    ((surfaceProduct D ((p : ℤ_[p])^L) ((p : ℤ_[p])^C) a b v w).toAddSubgroup.map
      (fourScale p j)).relIndex (surfaceP D ((p : ℤ_[p])^L) v w).toAddSubgroup =
      p^(4*j+(L+C+(L+T))-8*L) := by
  apply surface_relative_index p _ _ _ _ _ _ L j _ hv hj
  have hu : IsUnit ((a*v+D*b*w)^2-D*(b*v+a*w)^2) := by
    rw [show (a*v+D*b*w)^2-D*(b*v+a*w)^2 =
        (a^2-D*b^2)*(v^2-D*w^2) by ring,hn,one_mul]
    exact hv
  apply local_index D _ _ a b v w _ _ (L+C) (L+T) hn hu rfl rfl
  · rw [← pow_mul]; exact pow_dvd_pow _ (by omega)
  · rw [← pow_mul]; exact pow_dvd_pow _ (by omega)
  · rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) ((pow_dvd_pow _ hc).trans imagDiv)
  · rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) imagDiv
  · rw [pow_add]
    exact dvd_mul_right _ _
  · right
    rw [pow_add]
    simpa using mul_dvd_mul (dvd_refl ((p : ℤ_[p])^L * (p : ℤ_[p])^C))
      (realUnit.dvd (a := 1))
  · rcases imagExact with rfl | he
    · right
      rw [← pow_mul, Nat.mul_two]
    · left
      rw [pow_add]
      exact mul_dvd_mul (dvd_refl _) he

end Q473Plus.Surface
