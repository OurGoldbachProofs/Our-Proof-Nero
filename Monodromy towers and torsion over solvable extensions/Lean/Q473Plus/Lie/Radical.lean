import Mathlib

namespace Q473Plus.Lie.Greenberg

variable {R : Type*} [CommRing R] [IsDomain R] {p : R}

theorem split_mul (hp : Prime p) {x y : R} (a b : ℕ)
    (h : p^(a+b) ∣ x*y) : p^a ∣ x ∨ p^b ∣ y := by
  induction a generalizing x with
  | zero => simp
  | succ a ih =>
    by_cases hx : p ∣ x
    · obtain ⟨z, rfl⟩ := hx
      rw [Nat.succ_add, pow_succ', mul_assoc] at h
      rcases ih (x := z) ((mul_dvd_mul_iff_left hp.ne_zero).mp h) with hz | hy
      · left
        rw [pow_succ']
        exact mul_dvd_mul_left _ hz
      · exact Or.inr hy
    · right
      have aux (n : ℕ) (z : R) (hz : p^n ∣ x*z) : p^n ∣ z := by
        induction n generalizing z with
        | zero => simp
        | succ n hn =>
          obtain ⟨w,rfl⟩ := (hp.dvd_or_dvd ((dvd_pow_self p (Nat.succ_ne_zero n)).trans hz)).resolve_left hx
          rw [pow_succ', mul_left_comm x] at hz
          rw [pow_succ']
          exact mul_dvd_mul_left _ (hn w ((mul_dvd_mul_iff_left hp.ne_zero).mp hz))
      exact aux b y ((pow_dvd_pow p (by omega : b ≤ a+1+b)).trans h)

theorem split_power (hp : Prime p) {x : R} (a e : ℕ) (h : p^(e*a) ∣ x^e) :
    p^a ∣ x ∨ e = 0 := by
  induction e with
  | zero => exact Or.inr rfl
  | succ e ih =>
    by_cases he : e = 0
    · subst e
      left
      simpa using h
    rw [Nat.succ_mul, pow_succ x] at h
    rcases split_mul hp _ _ h with h' | h'
    · exact Or.inl ((ih h').resolve_right he)
    · exact Or.inl h'

theorem split_product (hp : Prime p) {ι : Type*} (s : Finset ι)
    (f : ι → R) (n : ℕ) (h : p^(s.card*n) ∣ ∏ i ∈ s, f i) (hn : 0 < n)
    (hs : s.Nonempty) : ∃ i ∈ s, p^n ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    by_cases hz : s = ∅
    · subst s
      exact ⟨i, by simp, by simpa using h⟩
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm, Finset.prod_insert hi] at h
    rcases split_mul hp _ _ h with h' | h'
    · exact ⟨i, by simp, h'⟩
    obtain ⟨j,hj,hf⟩ := ih h' (Finset.nonempty_iff_ne_empty.mpr hz)
    exact ⟨j, Finset.mem_insert_of_mem hj, hf⟩

/-- A single exponent and denominator budget for all choices of one
generator in each radical component. -/
theorem component (hp : Prime p) {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : ι → Set R) {e c n : ℕ} (he : 0 < e) (hn : 0 < n)
    (rep : ∀ f : ι → R, (∀ i, f i ∈ G i) → ∃ u : R, ¬ p^(c+1) ∣ u ∧
      p^(e*(Fintype.card ι*n)+c) ∣ u * (∏ i, f i)^e) :
    ∃ i, ∀ z ∈ G i, p^n ∣ z := by
  classical
  by_contra! bad
  choose f hf hbad using bad
  obtain ⟨u, hu, h⟩ := rep f hf
  have loss (a : ℕ) (y : R) (hxy : p^(a+c) ∣ u*y) : p^a ∣ y := by
    clear rep h
    induction c generalizing u with
    | zero =>
      rw [pow_one] at hu
      rw [Nat.add_zero] at hxy
      have aux (k : ℕ) (z : R) (hz : p^k ∣ u*z) : p^k ∣ z := by
        induction k generalizing z with
        | zero => simp
        | succ k ih =>
          obtain ⟨w,rfl⟩ := (hp.dvd_or_dvd ((dvd_pow_self p (Nat.succ_ne_zero k)).trans hz)).resolve_left hu
          rw [pow_succ', mul_left_comm u] at hz
          rw [pow_succ']
          exact mul_dvd_mul_left _ (ih w ((mul_dvd_mul_iff_left hp.ne_zero).mp hz))
      exact aux _ _ hxy
    | succ c ih =>
      by_cases hd : p ∣ u
      · obtain ⟨w,rfl⟩ := hd
        rw [pow_succ', mul_dvd_mul_iff_left hp.ne_zero] at hu
        rw [← Nat.add_assoc, pow_succ', mul_assoc, mul_dvd_mul_iff_left hp.ne_zero] at hxy
        exact ih w hu hxy
      · rw [Nat.add_comm] at hxy
        exact (split_mul hp (c+1) a hxy).resolve_left
          (fun hv => hd ((dvd_pow_self p (Nat.succ_ne_zero c)).trans hv))
  have hpow := (split_power hp _ _ (loss _ _ h)).resolve_right he.ne'
  obtain ⟨i, _, hi⟩ := split_product hp Finset.univ f n hpow hn Finset.univ_nonempty
  exact hbad i hi

end Q473Plus.Lie.Greenberg

