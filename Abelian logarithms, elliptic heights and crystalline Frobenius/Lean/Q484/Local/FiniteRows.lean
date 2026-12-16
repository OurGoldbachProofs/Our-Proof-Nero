import Q484.Local.InterpolationBound
import Q484.Local.FiniteCorrection

namespace Q484.Local

variable {K D : Type*} [Field K] [CharZero K] [DecidableEq D] [Fintype D]
  {s c : ℕ}

theorem rowNode_injective : Function.Injective (rowNode (s := s) K) := by
  intro i j h
  unfold rowNode at h
  exact Fin.ext (Nat.cast_injective (add_right_cancel h))

omit [CharZero K] in
theorem finiteVandermonde (v : AbsoluteValue K ℝ)
    (integral : ∀ z : ℤ, v (z : K) ≤ 1) (i : Fin s) (h : Fin c) :
    v (rowVandermonde (rowNode K) c i h) ≤ 1 := by
  change v (((i.val : K) + 1) ^ h.val) ≤ 1
  rw [map_pow]
  apply pow_le_one₀ (v.nonneg _)
  simpa using integral ((i.val : ℤ) + 1)

/-- The finite-place bound for the common right correction. -/
theorem finiteRows (v : AbsoluteValue K ℝ)
    (ultra : ∀ x y, v (x + y) ≤ max (v x) (v y))
    (integral : ∀ z : ℤ, v (z : K) ≤ 1)
    (S : Finset (Fin s)) (hc : S.card ≤ c) (V : Matrix (Fin c) (Fin s) K)
    (A : Matrix (Fin s × D) (Fin s × D) K)
    (block : ∀ i j : Fin s × D, i.1 ≠ j.1 → A i j = 0)
    (B : ℕ) (b M : ℝ) (hM : 0 < M)
    (hv : ∀ h j, v (rowLagrange (rowNode K) S c h j - V h j) ≤
      (v ((2 : K) ^ B))⁻¹ / M)
    (hm : ∀ i a d, v (A (i,a) (i,d)) ≤ M)
    (hb : ∀ i ∉ S, ∀ a d, v (A (i,a) (i,d)) ≤ (2 : ℝ) ^ b)
    (i j : Fin s) (a d : D) :
    v ((A * (1 - rowTensor D (rowVandermonde (rowNode (s := s) K) c * V)) :
      Matrix (Fin s × D) (Fin s × D) K) (i,a) (j,d)) ≤
      max (v ((2 : K) ^ B))⁻¹ ((2 : ℝ) ^ b * (v ((s.factorial : K) ^ c))⁻¹) := by
  have hf : (s.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
  have hy : 1 ≤ (v ((s.factorial : K) ^ c))⁻¹ := by
    rw [← one_div, le_div_iff₀ (v.pos (pow_ne_zero c hf)), one_mul]
    simpa using integral ((s.factorial : ℤ) ^ c)
  let _ := v.toNormedField
  exact finite_correction_bound ultra (rowNode K) rowNode_injective S hc V A block
    _ ((2 : ℝ) ^ b) M (v ((2 : K) ^ B))⁻¹ hy (by positivity) hM
    (inv_nonneg.mpr (v.nonneg _)) (finiteVandermonde v integral)
    (fun h k => rowLagrange_finite_bound S c hc h k v integral)
    hv hm hb i j a d

end Q484.Local
