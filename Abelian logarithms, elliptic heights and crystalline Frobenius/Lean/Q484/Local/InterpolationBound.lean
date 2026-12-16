import Q484.Local.Lagrange

namespace Q484.Local

open Polynomial

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}

private theorem rowDiff_dvd (j k : Fin s) (h : k ≠ j) :
    ((j.val : ℤ) - k.val) ∣ (s.factorial : ℤ) := by
  rcases lt_or_gt_of_ne (show k.val ≠ j.val from fun e => h (Fin.ext e)) with e | e
  · have d := Nat.dvd_factorial (show 0 < j.val - k.val by omega)
      (show j.val - k.val ≤ s by omega)
    rw [← Nat.cast_sub e.le]
    exact_mod_cast d
  · have d := Nat.dvd_factorial (show 0 < k.val - j.val by omega)
      (show k.val - j.val ≤ s by omega)
    rw [← neg_sub, neg_dvd, ← Nat.cast_sub e.le]
    exact_mod_cast d

def rowNode (K : Type*) [Field K] (i : Fin s) : K := (i.val : K) + 1

private theorem rowFactor_lift (j k : Fin s) (h : k ≠ j) :
    ∃ P : ℤ[X], P.map (Int.castRingHom K) =
      C (s.factorial : K) *
        ((X - C (rowNode K k)) * C ((rowNode K j - rowNode K k)⁻¹)) := by
  obtain ⟨m, hm⟩ := rowDiff_dvd j k h
  have eq : (s.factorial : K) = ((j.val : K) - k.val) * (m : K) := by
    exact_mod_cast hm
  have ne : ((j.val : K) - k.val) ≠ 0 := sub_ne_zero.mpr (by
    exact_mod_cast (show j.val ≠ k.val from fun e => h (Fin.ext e.symm)))
  refine ⟨(X - C ((k.val : ℤ) + 1)) * C m, ?_⟩
  simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C,
    Int.coe_castRingHom, Int.cast_add, Int.cast_natCast, Int.cast_one, rowNode,
    add_sub_add_right_eq_sub]
  rw [mul_left_comm, ← map_mul, eq, mul_comm _ (m : K), mul_assoc, mul_inv_cancel₀ ne, mul_one]

theorem rowBasis_lift (S : Finset (Fin s)) (j : Fin s) (c : ℕ) (hc : S.card ≤ c) :
    ∃ P : ℤ[X], P.map (Int.castRingHom K) =
      C ((s.factorial : K) ^ c) * rowBasis (rowNode K) S j := by
  have he : (S.erase j).card ≤ c := Finset.card_erase_le.trans hc
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  unfold rowBasis
  have h : ∀ k ∈ S.erase j, ∃ P : ℤ[X], P.map (Int.castRingHom K) =
      C (s.factorial : K) *
        ((X - C (rowNode K k)) * C ((rowNode K j - rowNode K k)⁻¹)) :=
    fun k hk => rowFactor_lift j k (Finset.mem_erase.mp hk).1
  choose! P hP using h
  refine ⟨C ((s.factorial : ℤ) ^ d) * ∏ k ∈ S.erase j, P k, ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_prod,
    Finset.prod_congr (rfl : S.erase j = S.erase j) hP, Finset.prod_mul_distrib, Finset.prod_const]
  rw [Polynomial.map_C]
  simp only [Int.coe_castRingHom, Int.cast_pow, Int.cast_natCast]
  simp only [pow_add, map_mul, map_pow]
  rw [mul_left_comm, mul_assoc]

theorem rowBasis_finite_bound (S : Finset (Fin s)) (j : Fin s) (c : ℕ)
    (hc : S.card ≤ c) (n : ℕ) (v : AbsoluteValue K ℝ)
    (integral : ∀ z : ℤ, v (z : K) ≤ 1) :
    v ((rowBasis (rowNode K) S j).coeff n) ≤ (v ((s.factorial : K) ^ c))⁻¹ := by
  obtain ⟨P, hP⟩ := rowBasis_lift (K := K) S j c hc
  have e := congrArg (fun p : K[X] => p.coeff n) hP
  simp only [coeff_map, Int.coe_castRingHom, coeff_C_mul] at e
  have h := integral (P.coeff n)
  rw [e, map_mul] at h
  have hf : (s.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
  rw [← one_div, le_div_iff₀ (v.pos (pow_ne_zero c hf)), mul_comm]
  exact h

theorem rowLagrange_finite_bound (S : Finset (Fin s)) (c : ℕ)
    (hc : S.card ≤ c) (n : Fin c) (j : Fin s) (v : AbsoluteValue K ℝ)
    (integral : ∀ z : ℤ, v (z : K) ≤ 1) :
    v (rowLagrange (rowNode K) S c n j) ≤ (v ((s.factorial : K) ^ c))⁻¹ := by
  by_cases hj : j ∈ S
  · simpa only [rowLagrange, Matrix.of_apply, ite_eq_left hj] using
      rowBasis_finite_bound S j c hc n.val v integral
  · simp only [rowLagrange, Matrix.of_apply, ite_eq_right hj, map_zero]
    exact inv_nonneg.mpr (v.nonneg _)

end Q484.Local
