import Q473Plus.Exact.MatrixLaw
import Q473Plus.Exact.Spectrum

namespace Q473Plus.Exact
open Matrix Filter

variable {p : ℕ} [Fact p.Prime] {ι κ S : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Finite S]

theorem matrixSpectrum (A B U V : S → Matrix ι ι ℚ_[p])
    (ua : ∀ s, U s * A s = 1) (bv : ∀ s, B s * V s = 1)
    (phase : ℕ → S) {q : ℕ} (hq : 0 < q)
    (cycle : ∀ᶠ n in atTop, phase (n+q) = phase n)
    (e : ℕ → ι → ℤ) (r : ι → ℚ) (b : S → ι → ℚ)
    (law : ∀ᶠ n in atTop, ∀ i, (e n i : ℚ) = r i * 2^n + b (phase n) i)
    (f : κ ↪ ι) (best : ∀ g : κ ↪ ι, (∑ i, r (f i)) ≤ ∑ i, r (g i)) :
    ∃ c : ℕ → ℚ, Function.Periodic c q ∧ ∀ᶠ n in atTop,
      minorMinimum κ (A (phase n) * diagonal (fun i => (p : ℚ_[p]) ^ e n i) * B (phase n))
        ((∑ i, r (f i)) * 2^n + c n) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp law
  have localLaw (s : S) : ∃ d : ℚ, ∀ᶠ n : ℕ in atTop, phase n = s →
      minorMinimum κ (A s * diagonal (fun i => (p : ℚ_[p]) ^ e n i) * B s)
        ((∑ i, r (f i)) * 2^n + d) := by
    let P := fun n => N ≤ n ∧ phase n = s
    by_cases h : ∀ k : ℕ, ∃ n ≥ k, P n
    · let bound := fun z : ι × ι =>
        max (max ‖A s z.1 z.2‖ ‖B s z.1 z.2‖) (max ‖U s z.1 z.2‖ ‖V s z.1 z.2‖)
      obtain ⟨C,hC⟩ := (Set.finite_range bound).bddAbove
      have le (i j : ι) : bound (i,j) ≤ max C 0 :=
        (hC (Set.mem_range_self (i,j))).trans (le_max_left _ _)
      obtain ⟨d,hd⟩ := matrixPhaseLaw (A s) (B s) (U s) (V s) (ua s) (bv s)
        (max C 0) (le_max_right _ _)
        (fun i j => (max_le_iff.mp (max_le_iff.mp (le i j)).1).1)
        (fun i j => (max_le_iff.mp (max_le_iff.mp (le i j)).1).2)
        (fun i j => (max_le_iff.mp (max_le_iff.mp (le i j)).2).1)
        (fun i j => (max_le_iff.mp (max_le_iff.mp (le i j)).2).2)
        e r (b s) P h (fun n hn i => by rw [hN n hn.1 i,hn.2]) f best
      refine ⟨d,?_⟩
      filter_upwards [eventually_ge_atTop N,hd] with n hn hv he
      exact hv ⟨hn,he⟩
    · push Not at h
      obtain ⟨k,hk⟩ := h
      refine ⟨0,?_⟩
      filter_upwards [eventually_ge_atTop N,eventually_ge_atTop k] with n hn hnk he
      exact (hk n hnk ⟨hn,he⟩).elim
  choose d hd using localLaw
  obtain ⟨c,hc,he⟩ := periodicExtension hq (fun n => d (phase n))
    (cycle.mono fun _ h => congrArg d h)
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_all.mpr hd,he] with n h e'
  rw [← e']
  exact h (phase n) rfl

end Q473Plus.Exact
