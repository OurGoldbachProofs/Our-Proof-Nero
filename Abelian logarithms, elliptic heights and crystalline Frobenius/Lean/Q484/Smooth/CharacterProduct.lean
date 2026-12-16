import Mathlib

namespace Q484.Smooth

/-- The single-variable character and the matrix for multiplication
    by the truncated exponential, in increasing degree order. -/
noncomputable def characterJet (J : ℕ) (w : ℂ) (j : Fin J) : ℂ :=
  w ^ j.val / (j.val.factorial : ℂ)

noncomputable def characterShift (J : ℕ) (v : ℂ) : Matrix (Fin J) (Fin J) ℂ :=
  Matrix.of fun i j => if j.val ≤ i.val then
    v ^ (i.val - j.val) / ((i.val - j.val).factorial : ℂ) else 0

theorem character_convolution (v w : ℂ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1),
      v ^ (n - j) / ((n - j).factorial : ℂ) * (w ^ j / (j.factorial : ℂ))) =
      (v + w) ^ n / (n.factorial : ℂ) := by
  rw [add_comm v w, add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have h : (n.choose j : ℂ) * (j.factorial : ℂ) * ((n-j).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hj' : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hd : ((n-j).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-j)
  field_simp
  rw [← h]
  ring

theorem characterShift_mulVec (J : ℕ) (v w : ℂ) :
    (characterShift J v).mulVec (characterJet J w) = characterJet J (v + w) := by
  funext i
  let f : ℕ → ℂ := fun j => (if j ≤ i.val then
    v ^ (i.val - j) / ((i.val - j).factorial : ℂ) else 0) * (w ^ j / (j.factorial : ℂ))
  change (∑ j : Fin J, f j.val) = (v + w) ^ i.val / (i.val.factorial : ℂ)
  rw [Fin.sum_univ_eq_sum_range f J, ← character_convolution]
  have hs : (∑ j ∈ Finset.range (i.val + 1), f j) = ∑ j ∈ Finset.range J, f j := by
    refine Finset.sum_subset (Finset.range_mono (show i.val + 1 ≤ J from i.isLt)) ?_
    intro j _ hj
    have h : ¬ j ≤ i.val := fun he => hj (Finset.mem_range.mpr (Nat.lt_succ_of_le he))
    simp [f, h]
  rw [← hs]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp [f, Nat.le_of_lt_succ (Finset.mem_range.mp hj)]

/-- The finite Fourier scalar multiplies the translated column, lines 498–502. -/
theorem characterShift_phase (J : ℕ) (v w z t : ℂ) :
    (Complex.exp z • characterShift J v).mulVec (Complex.exp t • characterJet J w) =
      Complex.exp (z + t) • characterJet J (v + w) := by
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul, characterShift_mulVec, smul_smul,
    Complex.exp_add]

end Q484.Smooth
