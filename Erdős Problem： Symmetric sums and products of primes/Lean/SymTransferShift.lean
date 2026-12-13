import SymTransferFinite
import SymTransferBohr
open SymPrime
open scoped Classical ENNReal
namespace SymTransfer

set_option maxHeartbeats 800000 in
theorem shift_finite {R : Set ℕ} {σ B M : ℝ} {ω : Ω} {C : ℕ}
    (hc : ∀ n : ℕ, 1 ≤ n → ∃ i ∈ R, n ≤ i ∧ i ≤ n+C)
    (hs : σ = 1 ∨ σ = -1) (mono : Monotone ω) (zero : ω 0 = 0)
    (visit : ∃ j : ℤ, (C:ℝ) ≤ σ * j ∧ |ω j| ≤ M ∧ bad R σ B (shift j ω)) :
    (∑' n : ℕ, if 0<n ∧ 2*M < σ*(ω n+ω (-↑n)) then (n:ℝ≥0∞)⁻¹ else 0) < ∞ := by
  obtain ⟨j,hj,hm,hb⟩ := visit
  let A : Set ℕ := {n | 0 < n ∧ 2*M < σ * (ω n + ω (-↑n))}
  let D : Set ℕ := {i | i ∈ R ∧ 0 < i ∧ 0 < σ * (shift j ω i + shift j ω (-↑i))}
  have fin : (∑' i : ℕ, if i ∈ D then (i : ℝ≥0∞)⁻¹ else 0) < ∞ := by
    simpa only [D, Set.mem_ofPred_eq] using bad_finite hb
  suffices hs' : (∑' i : ℕ, if i ∈ A then (i : ℝ≥0∞)⁻¹ else 0) < ∞ by
    simpa only [A, Set.mem_ofPred_eq] using hs'
  refine lt_of_eq_of_lt ?_ (harmonic_shift (A := A) (B := D) (C := C) ?_ ?_ (by simp [A]))
  · apply tsum_congr; intro n; by_cases h : n ∈ A <;> simp [h]
  rotate_left
  · refine lt_of_eq_of_lt ?_ fin
    apply tsum_congr; intro n; by_cases h : n ∈ D <;> simp [h]
  intro n hn npos
  obtain ⟨i,hi,ni,ic⟩ := hc n npos
  refine ⟨i,⟨hi,by omega,?_⟩,ni,ic⟩
  have hh : 2*M < σ * (ω n + ω (-↑n)) := hn.2
  simp only [shift,zero,add_zero]
  rcases hs with rfl|rfl
  · rw [one_mul] at hj
    have : (C:ℤ) ≤ j := by exact_mod_cast hj
    linarith [(abs_le.mp hm).2, mono (show (n:ℤ) ≤ ↑i+j by omega),
      mono (show -(n:ℤ) ≤ -↑i+j by omega)]
  · rw [neg_one_mul] at hj
    have : (C:ℤ) ≤ -j := by exact_mod_cast hj
    linarith [(abs_le.mp hm).1, mono (show (i:ℤ)+j ≤ ↑n by omega),
      mono (show -(i:ℤ)+j ≤ -↑n by omega)]
#print axioms shift_finite
end SymTransfer

