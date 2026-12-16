import Q473Plus.Transvection

namespace Q473Plus

theorem integral_scalar_of_trace_degree {F : Type*} [Field F] [CharZero F]
    (a : F) (n : ℕ) (hn : n ≠ 0) (t d : ℤ)
    (ht : (n : F) * a = t) (hd : a ^ n = d) : ∃ z : ℤ, a = z := by
  let q := (t : ℚ) / n
  have eq : algebraMap ℚ F q = a := by
    rw [show q = (t : ℚ) / n from rfl,map_div₀,map_intCast,map_natCast,
      div_eq_iff (Nat.cast_ne_zero.mpr hn),mul_comm,ht]
  have h : q ^ n = (d : ℚ) := by
    apply (algebraMap ℚ F).injective
    rw [map_pow,eq,map_intCast,hd]
  have hi : IsIntegral ℤ (q ^ n) := by
    rw [h]
    simpa using (isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := d))
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := ℤ) (K := ℚ) (x := q) (n := n) (Nat.pos_of_ne_zero hn) hi
  refine ⟨z,?_⟩
  rw [← eq,← hz]
  simp

end Q473Plus

