import Mathlib

namespace Q473Plus.Exact

theorem stateCycle {S : Type*} [Finite S] (s : ℕ → S) (start : ℕ)
    (step : ∀ n ≥ start, ∀ m ≥ start, s n = s m → s (n+1) = s (m+1)) :
    ∃ N ≥ start, ∃ p : ℕ, 0 < p ∧ ∀ n ≥ N, s (n+p) = s n := by
  obtain ⟨a,b,hab,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => s (start+i))
  have collision : ∃ i j : ℕ, i < j ∧ s (start+i) = s (start+j) := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a,b,h,he⟩
    · exact ⟨b,a,h,he.symm⟩
  obtain ⟨i,j,hij,h⟩ := collision
  refine ⟨start+i, by omega, j-i, by omega, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rw [show start+i+(j-i) = start+j by omega, h]
  | succ n hn ih =>
    rw [show n+1+(j-i) = n+(j-i)+1 by omega]
    exact step _ (by omega) _ (by omega) ih

theorem depthLaw {N p : ℕ} (hp : 0 < p) (d : ℕ → ℚ)
    (double : ∀ n ≥ N, d (n+p+1) - d (n+1) = 2 * (d (n+p) - d n))
    (diverge : ∀ c : ℚ, ∃ k, ∀ n ≥ k, c < d n) :
    ∃ r : ℚ, 0 < r ∧ ∀ n ≥ N, d (n+p) - r*2^(n+p) = d n - r*2^n := by
  let r := (d (N+p) - d N) / (2^N * (2^p-1))
  have pos : 0 < (2:ℚ)^p - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hp.ne')
  have diff : ∀ n ≥ N, d (n+p) - d n = r * (2^n * (2^p - 1)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact (div_mul_cancel₀ _ (by positivity : (2:ℚ)^N * (2^p-1) ≠ 0)).symm
    | succ n hn ih =>
      rw [show n+1+p = n+p+1 by omega, double n hn, ih, pow_succ]
      ring
  refine ⟨r, ?_, ?_⟩
  · by_contra! hr
    obtain ⟨k,hk⟩ := diverge (d N)
    have le : ∀ j : ℕ, d (N+j*p) ≤ d N := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc]
        exact le_trans (sub_nonpos.mp ((diff (N+j*p) (by omega)).trans_le
          (mul_nonpos_of_nonpos_of_nonneg hr (by positivity)))) ih
    exact (hk (N+k*p) (by have := Nat.le_mul_of_pos_right k hp; omega)).not_ge (le k)
  · intro n hn
    rw [pow_add]
    linarith only [diff n hn]

theorem finiteStateDepths {S I : Type*} [Finite S] (s : ℕ → S) (start : ℕ)
    (step : ∀ n ≥ start, ∀ m ≥ start, s n = s m → s (n+1) = s (m+1))
    (d : I → ℕ → ℤ) (offset : I → S → ℤ)
    (recurrence : ∀ i n, start ≤ n → d i (n+1) = 2 * d i n + offset i (s n))
    (diverge : ∀ i (c : ℚ), ∃ k, ∀ n ≥ k, c < (d i n : ℚ)) :
    ∃ N ≥ start, ∃ p : ℕ, 0 < p ∧ (∀ n ≥ N, s (n+p) = s n) ∧
      ∀ i, ∃ r : ℚ, 0 < r ∧ ∀ n ≥ N,
        (d i (n+p) : ℚ) - r*2^(n+p) = (d i n : ℚ) - r*2^n := by
  obtain ⟨N,hN,p,hp,cycle⟩ := stateCycle s start step
  refine ⟨N,hN,p,hp,cycle,?_⟩
  intro i
  apply depthLaw hp (fun n => (d i n : ℚ)) _ (diverge i)
  intro n hn
  rw [recurrence i (n+p) (by omega), recurrence i n (by omega), cycle n hn]
  push_cast
  ring

end Q473Plus.Exact
