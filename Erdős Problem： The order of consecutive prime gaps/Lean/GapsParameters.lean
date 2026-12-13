import GapsBase
open Filter Real
namespace Gaps

theorem parameters (m K₀ : ℕ) (hm : 21600 + K₀ ≤ m) :
    ∃ B : ℕ, 0 < B ∧ 21600 ∣ 100*B ∧ K₀ ≤ 100*B ∧
      192*(m:ℝ) ≤ Real.log (100*B:ℕ) ∧ Real.log (100*B:ℕ) ≤ 192*(m:ℝ)+1 := by
  let q := ⌈Real.exp (192*m) / 21600⌉₊
  have he := Real.add_one_le_exp (192*(m:ℝ))
  have hm' : (21600:ℝ) + K₀ ≤ m := by exact_mod_cast hm
  have hl : Real.exp (192*m) ≤ (↑(100*(216*q)) : ℝ) := by
    push_cast
    have h : Real.exp (192*m) / 21600 ≤ (q : ℝ) := Nat.le_ceil _
    linarith
  have hu : (↑(100*(216*q)) : ℝ) ≤ Real.exp (192*m+1) := by
    have h : (q:ℝ) < Real.exp (192*m) / 21600 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    rw [Real.exp_add]
    push_cast
    linarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (192*m)).le,
      Nat.cast_nonneg (α := ℝ) K₀]
  have hp : (0:ℝ) < (↑(100*(216*q)) : ℝ) := (Real.exp_pos _).trans_le hl
  refine ⟨216*q,?_,⟨q,by ring⟩,?_,(Real.le_log_iff_exp_le hp).2 hl,(Real.log_le_iff_le_exp hp).2 hu⟩
  · have a : (0:ℕ) < 100*(216*q) := by exact_mod_cast hp
    omega
  · have a : (K₀:ℝ) ≤ (↑(100*(216*q)) : ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) K₀]
    exact_mod_cast a

theorem fixed_parameters (k : ℕ)
    (sieve : ∀ᶠ k : ℕ in Filter.atTop, ∀ K : ℕ, 216 ∣ K →
      192*(k:ℝ) ≤ Real.log K → Real.log K ≤ 192*k+1 → FixedMoments k K) :
    ∃ m B, 400*k ≤ m ∧ 0 < B ∧ FixedMoments m (100*B) := by
  obtain ⟨m,hs,hm⟩ := (sieve.and (eventually_ge_atTop (21600+400*k))).exists
  obtain ⟨B,hB,dvd,_,lo,hi⟩ := parameters m (400*k) hm
  exact ⟨m,B,by omega,hB,hs _ (dvd_trans (by decide : 216 ∣ 21600) dvd) lo hi⟩

#print axioms parameters
#print axioms fixed_parameters
end Gaps
