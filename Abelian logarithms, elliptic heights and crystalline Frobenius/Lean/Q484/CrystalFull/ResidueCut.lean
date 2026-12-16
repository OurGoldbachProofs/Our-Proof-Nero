import Mathlib

namespace Q484.CrystalFull
open Polynomial IsLocalRing

variable {K : Type*} [Field K]

private theorem integral_if_all_valuations (x : K) (h : ∀ V : ValuationSubring K, x ∈ V) :
    x ∈ integralClosure ℤ K := by
  change x ∈ (integralClosure ℤ K).toSubring
  rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := (integralClosure ℤ K).toSubring),Subring.mem_iInf]
  exact fun V => h V.1

theorem primitive_residue_index (V : ValuationSubring K) (f : ℤ[X])
    (hf : f.IsPrimitive) :
    ∃ m ∈ f.support, (f.coeff m : ResidueField V) ≠ 0 ∧
      ∀ i ∈ f.support, m < i → (f.coeff i : ResidueField V) = 0 := by
  classical
  let S := f.support.filter fun i => (f.coeff i : ResidueField V) ≠ 0
  have hs : S.Nonempty := by
    by_contra hn
    let φ := algebraMap ℤ (ResidueField V)
    have hd : f.contentIdeal ≤ RingHom.ker φ := by
      rw [contentIdeal_def,Ideal.span_le]
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_coeffs_iff.mp (show a ∈ f.coeffs from ha)
      rw [SetLike.mem_coe,RingHom.mem_ker]
      change (f.coeff i : ResidueField V) = 0
      exact Classical.byContradiction fun he => hn ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
    rw [(isPrimitive_iff_contentIdeal_eq_top f).mp hf] at hd
    have h1 : φ 1 = 0 := hd (show (1 : ℤ) ∈ (⊤ : Ideal ℤ) from trivial)
    exact one_ne_zero ((map_one φ).symm.trans h1)
  obtain ⟨hm,hm'⟩ := Finset.mem_filter.mp (S.max'_mem hs)
  refine ⟨S.max' hs,hm,hm',fun i hi hlt => ?_⟩
  by_contra ne
  exact hlt.not_ge (S.le_max' i (Finset.mem_filter.mpr ⟨hi,ne⟩))

set_option maxHeartbeats 600000 in
theorem integral_cut (f : ℤ[X]) (x : K) (hx : x ≠ 0) (hf : aeval x f = 0) (m : ℕ) :
    let y := ∑ i ∈ f.support.filter (m ≤ ·), (f.coeff i : K) * x ^ (i-m)
    y ∈ integralClosure ℤ K ∧ x*y ∈ integralClosure ℤ K := by
  let y := ∑ i ∈ f.support.filter (m ≤ ·), (f.coeff i : K) * x ^ (i-m)
  let z := ∑ i ∈ f.support.filter (fun i => ¬ m ≤ i), (f.coeff i : K) * (x⁻¹) ^ (m-i-1)
  have hz : x*y = -z := by
    apply mul_left_cancel₀ (pow_ne_zero m hx)
    rw [mul_neg,← add_eq_zero_iff_eq_neg, mul_left_comm (x^m) x y]
    have hmain : x^m*y = ∑ i ∈ f.support.filter (m ≤ ·), (f.coeff i : K) * x ^ i := by
      unfold y
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_left_comm,← pow_add,Nat.add_sub_of_le (Finset.mem_filter.mp hi).2]
    have hlow : x^m*z = x * ∑ i ∈ f.support.filter (fun i => ¬ m ≤ i),
        (f.coeff i : K) * x ^ i := by
      unfold z
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hmi := (Finset.mem_filter.mp hi).2
      have e : x^m = x^(i+1) * x^(m-i-1) := by rw [← pow_add]; congr 1; omega
      rw [e,inv_pow,pow_succ]
      field_simp
    rw [hmain,hlow,← mul_add]
    rw [aeval_def,Polynomial.eval₂_eq_sum,Polynomial.sum_def] at hf
    rw [Finset.sum_filter_add_sum_filter_not]
    have eq : (∑ i ∈ f.support, (f.coeff i : K) * x ^ i) = 0 := by simpa using hf
    rw [eq,mul_zero]
  have both (V : ValuationSubring K) : y ∈ V ∧ x*y ∈ V := by
    have integer (n : ℤ) : (n : K) ∈ V.toSubring := by
      have h : V.toSubring.subtype (n : V.toSubring) ∈ V.toSubring := (n : V.toSubring).property
      rwa [map_intCast] at h
    rcases V.mem_or_inv_mem x with h | h
    · have hy : y ∈ V := V.toSubring.sum_mem fun i _ => V.toSubring.mul_mem (integer _) (V.toSubring.pow_mem h _)
      exact ⟨hy,V.toSubring.mul_mem h hy⟩
    · have hxy : x*y ∈ V := by
        rw [hz]
        exact V.toSubring.neg_mem (V.toSubring.sum_mem fun i _ => V.toSubring.mul_mem (integer _) (V.toSubring.pow_mem h _))
      exact ⟨by simpa [←mul_assoc,hx] using V.toSubring.mul_mem h hxy,hxy⟩
  exact ⟨integral_if_all_valuations y (fun V => (both V).1),
    integral_if_all_valuations (x*y) (fun V => (both V).2)⟩

end Q484.CrystalFull



