import Mathlib

namespace Q484.Crystal

variable {k : Type*} [Field k]

private theorem intDegree_power (x : RatFunc k) (hx : x ≠ 0) (n : ℕ) :
    (x ^ n).intDegree = (n : ℤ) * x.intDegree := by
  induction n with
  | zero => simp [RatFunc.intDegree_one]
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

theorem ratFunc_pow_ne_X (x : RatFunc k) {n : ℕ} (hn : 1 < n) :
    x ^ n ≠ RatFunc.X := by
  intro h
  have hx : x ≠ 0 := by
    intro he
    rw [he, zero_pow (by omega : n ≠ 0)] at h
    exact RatFunc.X_ne_zero h.symm
  have hd := congrArg RatFunc.intDegree h
  rw [intDegree_power x hx, RatFunc.intDegree_X] at hd
  have hn' : (1 : ℤ) < n := by exact_mod_cast hn
  rcases le_or_gt x.intDegree 0 with hle | hgt
  · have := mul_nonpos_of_nonneg_of_nonpos (by omega : (0 : ℤ) ≤ n) hle
    omega
  · have := mul_le_mul_of_nonneg_left (by omega : 1 ≤ x.intDegree) (by omega : (0 : ℤ) ≤ n)
    nlinarith

theorem frobParameter_not_separable {p a : ℕ} [Fact p.Prime] [CharP k p]
    {L : Type*} [Field L] [Algebra (RatFunc k) L] (ha : 0 < a) {y : L}
    (hy : y ^ (p ^ a) = algebraMap (RatFunc k) L RatFunc.X) :
    ¬ IsSeparable (RatFunc k) y := by
  intro hsep
  have hdeg : (minpoly (RatFunc k) y).natSepDegree = 1 :=
    (minpoly.natSepDegree_eq_one_iff_pow_mem p).2 ⟨a, RatFunc.X, hy.symm⟩
  change (minpoly (RatFunc k) y).Separable at hsep
  rw [hsep.natSepDegree_eq_natDegree, minpoly.natDegree_eq_one_iff] at hdeg
  obtain ⟨x, rfl⟩ := hdeg
  rw [← map_pow] at hy
  exact ratFunc_pow_ne_X x (one_lt_pow₀ (Fact.out : p.Prime).one_lt (ne_of_gt ha))
    ((algebraMap (RatFunc k) L).injective hy)

end Q484.Crystal
