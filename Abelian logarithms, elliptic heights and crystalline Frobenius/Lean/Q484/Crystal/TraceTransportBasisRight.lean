import Q484.Crystal.TraceTransportBasisGapUnit

namespace Q484.Crystal
open Polynomial
variable {R B D T : Type*} [CommRing R] [CommRing B] [CommRing D] [CommRing T]
    [Algebra R B] [Algebra R D] [Algebra R T] [Algebra B T] [Algebra D T]
    [IsScalarTower R B T] [IsScalarTower R D T]

set_option maxHeartbeats 1000000 in
theorem trace_transport_basis_right (x y : B) (t z : D)
    (e : B ≃ₗ[R] (Fin 3 → R[X])) (c : D ≃ₗ[R] (Fin 3 → R[X]))
    (E : T ≃ₗ[R] (Fin 3 → ℤ →₀ R))
    (he : ∀ f, e.symm f = ∑ i : Fin 3, x^(i:ℕ) * aeval y (f i))
    (hc : ∀ f, c.symm f = ∑ i : Fin 3, t^(i:ℕ) * aeval z (f i))
    (ht : algebraMap D T t = algebraMap B T x * algebraMap D T z)
    (hz : algebraMap B T y * algebraMap D T z = 1)
    (frac : ∀ (w : T) (n : ℕ) (a : B), w * algebraMap B T y ^ n = algebraMap B T a →
      ∀ i j, E w i j = traceLaurentLeft (e a) i (j+n)) (w : D) :
    E (algebraMap D T w) = traceLaurentRight (c w) := by
  funext i
  apply Finsupp.ext
  intro j
  have term (k : Fin 3) (p : R[X]) :
      E (algebraMap D T (t^(k:ℕ) * aeval z p)) i j =
        if i = k then (if j ≤ -(i.val : ℤ) then p.coeff (-(i.val : ℤ) - j).toNat else 0)
        else 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, mul_add, map_add, map_add, Pi.add_apply, Finsupp.add_apply, hp, hq,
        coeff_add]
      split_ifs <;> simp
    | monomial n r =>
      rw [← C_mul_X_pow_eq_monomial, map_mul (aeval z), aeval_C, map_pow (aeval z), aeval_X]
      have den : algebraMap D T (t^(k:ℕ) * (algebraMap R D r * z^n)) *
          algebraMap B T y ^ (k.val+n) = algebraMap B T (algebraMap R B r * x^(k:ℕ)) := by
        simp only [map_mul, map_pow, ht, ← IsScalarTower.algebraMap_apply]
        calc
          _ = algebraMap R T r * algebraMap B T x ^ (k:ℕ) *
              (algebraMap B T y * algebraMap D T z) ^ (k.val+n) := by
                simp only [mul_pow, pow_add]
                ring
          _ = _ := by rw [hz, one_pow, mul_one]
      rw [frac _ _ _ den, trace_transport_basis_single x y e he, trace_laurent_left,
        C_mul_X_pow_eq_monomial]
      by_cases hi : i = k
      · subst k
        rw [Nat.cast_add]
        by_cases eq : j + (i.val + (n : ℤ)) = 0
        · have a : j ≤ -(i.val : ℤ) := by omega
          have b : (-(i.val : ℤ) - j).toNat = n := by omega
          simp [eq, a, b]
        · have L : (if 0 ≤ j + (i.val + (n : ℤ)) then
                (C r).coeff (j + (i.val + (n : ℤ))).toNat else 0) = 0 := by
            split
            · have a : (j + (i.val + (n : ℤ))).toNat ≠ 0 := by omega
              simp [coeff_C, a, Ne.symm a]
            · rfl
          have H : (if j ≤ -(i.val : ℤ) then
                (monomial n r).coeff (-(i.val : ℤ) - j).toNat else 0) = 0 := by
            split
            · have b : (-(i.val : ℤ) - j).toNat ≠ n := by omega
              simp [coeff_monomial, b, Ne.symm b]
            · rfl
          simpa only [ite_true, eq_self] using L.trans H.symm
      · simp [hi]
  have hw := hc (c w)
  rw [c.symm_apply_apply] at hw
  conv_lhs => rw [hw, Fin.sum_univ_three, map_add, map_add, map_add, map_add]
  rw [trace_laurent_right]
  simp only [Pi.add_apply, Finsupp.add_apply, term]
  fin_cases i <;> simp

end Q484.Crystal





