import Q473Plus.Effect.RightAction
namespace Q473Plus.Effect.Coleman
open Q473.Polar
variable {R : Type*} [Ring R] [StarRing R] {P : ℕ}

def herm (x y : R × R) := star x.1 * y.1 + star x.2 * y.2

theorem herm_add_left (x y z : R × R) :
    herm (x+y) z = herm x z + herm y z := by
  simp only [herm, Prod.fst_add, Prod.snd_add, star_add, add_mul]
  abel

theorem herm_add_right (x y z : R × R) :
    herm x (y+z) = herm x y + herm x z := by
  simp only [herm, Prod.fst_add, Prod.snd_add, mul_add]
  abel

theorem herm_int_left (a : ℤ) (x y : R × R) : herm (a • x) y = a • herm x y := by
  simp only [herm, Prod.smul_fst, Prod.smul_snd, star_zsmul, smul_mul_assoc, smul_add]

theorem herm_int_right (a : ℤ) (x y : R × R) : herm x (a • y) = a • herm x y := by
  simp only [herm, Prod.smul_fst, Prod.smul_snd, mul_smul_comm, smul_add]

def pairHerm (x y : Pairs R) := herm x.1 y.1 + herm x.2 y.2

theorem mixed_herm (a c : ℤ) (x y : Pairs R) :
    pairHerm (polarMix a c x) (polarMix a c y) =
    (a^2 + 1) • herm (x.1 + c • x.2) (y.1 + c • y.2) +
    (2*a*c + 1) • herm x.2 y.2 + a • (herm x.1 y.2 + herm x.2 y.1) := by
  simp only [pairHerm, polarMix_apply, herm_add_left, herm_add_right,
    herm_int_left, herm_int_right]
  module

theorem core_cross (s : PolarPrime P) (z : R) (x y : Pairs R) :
    herm x.1 (polarCore s.p (skew z) y).2 + herm (polarCore s.p (skew z) x).2 y.1 =
      (s.p^2 : ℕ) • (herm x.1 y.2 + herm x.2 y.1) := by
  rw [polarCore_apply, polarCore_apply]

  have he : herm (skew z x.1) y.1 = -herm x.1 (skew z y.1) := skew_adjoint z x.1 y.1
  simp only [← Nat.cast_smul_eq_nsmul ℤ, herm_add_right, herm_add_left, herm_int_left,
    herm_int_right, he, smul_add]
  abel

end Q473Plus.Effect.Coleman

