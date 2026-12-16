import Q484.Rank.DivisionAlgebra

namespace Q484.Rank

theorem finiteInverse {S : Type*} [Ring S] [CharZero S]
    [NoZeroDivisors (TensorProduct ℤ ℚ S)]
    [FiniteDimensional ℚ (TensorProduct ℤ ℚ S)]
    (hfaith : Function.Injective (rationalTensor S)) (s : S) (hs : s ≠ 0) :
    ∃ (t : S) (n : ℕ), 0 < n ∧ s * t = n • (1 : S) ∧ t * s = n • (1 : S) := by
  let _ := rationalTensor_nontrivial (S := S)
  have hne : rationalTensor S s ≠ 0 := fun h => hs (hfaith (h.trans (map_zero _).symm))
  let L := LinearMap.mul ℚ (TensorProduct ℤ ℚ S) (rationalTensor S s)
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change rationalTensor S s * x = 0 at hx
    exact (mul_eq_zero.mp hx).resolve_left hne
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.mp hi) 1
  change rationalTensor S s * x = 1 at hx
  have hx' : x * rationalTensor S s = 1 := by
    apply hi
    change rationalTensor S s * (x * rationalTensor S s) = rationalTensor S s * 1
    rw [← mul_assoc, hx, one_mul, mul_one]
  obtain ⟨a, ha, y, hy⟩ := rationalTensor_denominator x
  have hpos : ∃ (n : ℕ) (t : S), 0 < n ∧ n • x = rationalTensor S t := by
    rcases lt_or_gt_of_ne ha with h | h
    · refine ⟨(-a).toNat, -y, by omega, ?_⟩
      rw [← natCast_zsmul, Int.toNat_of_nonneg (by omega : 0 ≤ -a), neg_smul, hy, map_neg]
    · refine ⟨a.toNat, y, by omega, ?_⟩
      rw [← natCast_zsmul, Int.toNat_of_nonneg h.le, hy]
  obtain ⟨n, t, hn, ht⟩ := hpos
  refine ⟨t, n, hn, hfaith ?_, hfaith ?_⟩
  · rw [rationalTensor_mul, ← ht, mul_smul_comm, hx, map_nsmul, rationalTensor_one]
  · rw [rationalTensor_mul, ← ht, smul_mul_assoc, hx', map_nsmul, rationalTensor_one]

end Q484.Rank

