import Q484.Spectral.Dyadic

namespace Q484.Spectral

/-- The transpose Vandermonde system interpolates the desired moments. -/
theorem laurent_moments (L : ℕ) (x : Fin (2 * L + 1) → ℂ)
    (hx : Function.Injective x) (hn : ∀ j, x j ≠ 0) (f : ℤ → ℂ) :
    ∃ w : Fin (2 * L + 1) → ℂ, ∀ i : ℤ, -(L : ℤ) ≤ i → i ≤ L →
      f i = ∑ j, w j * x j ^ i := by
  let A := (Matrix.vandermonde x).transpose
  let y := fun i : Fin (2 * L + 1) => f ((i.val : ℤ) - L)
  let v := (A⁻¹).mulVec y
  have hd : A.det ≠ 0 := by
    unfold A
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hx
  have h : A.mulVec v = y := by
    unfold v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hd),
      Matrix.one_mulVec]
  refine ⟨fun j => v j * x j ^ L, ?_⟩
  intro i hi hi'
  let k : Fin (2 * L + 1) := ⟨(i + L).toNat, by omega⟩
  have hk : (k.val : ℤ) = L + i := by dsimp [k]; omega
  have hy : y k = f i := by unfold y; rw [hk]; congr 1; omega
  rw [← hy, ← h]
  unfold Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  change (Matrix.vandermonde x) j k * v j = v j * x j ^ L * x j ^ i
  rw [Matrix.vandermonde_apply, mul_assoc,
    ← zpow_natCast (x j) L, ← zpow_add₀ (hn j), ← hk, zpow_natCast, mul_comm]

/-- Lines 4802–4806. The same weights work for every entry, regardless of support. -/
theorem dyadicTrunc_interpolate (L m : ℕ) (x : Fin (2 * L + 1) → ℂ)
    (hx : Function.Injective x) (hn : ∀ j, x j ≠ 0) :
    ∃ w : Fin (2 * L + 1) → ℂ, ∀ (s : Finset ℤ) (c : ℤ → ℤ),
      (∀ i ∈ s, -(L : ℤ) ≤ i ∧ i ≤ L) →
      (dyadicTrunc s c m : ℂ) = ∑ j, w j * ∑ i ∈ s, (c i : ℂ) * x j ^ i := by
  obtain ⟨w, hw⟩ := laurent_moments L x hx hn
    (fun i => if -(m : ℤ) ≤ i then (2 : ℂ) ^ i else 0)
  refine ⟨w, ?_⟩
  intro s c hs
  unfold dyadicTrunc
  rw [Complex.ofReal_sum, Finset.sum_filter]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := hw i (hs i hi).1 (hs i hi).2
  calc
    _ = (c i : ℂ) * (if -(m : ℤ) ≤ i then (2 : ℂ) ^ i else 0) := by
      split_ifs <;> simp
    _ = _ := by
      rw [hi', Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end Q484.Spectral
