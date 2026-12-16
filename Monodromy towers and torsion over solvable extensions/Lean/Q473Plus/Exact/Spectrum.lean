import Q473Plus.Exact.Recurrence
import Q473Plus.Exact.Phase

namespace Q473Plus.Exact
open Filter

theorem periodicExtension {p : ℕ} (hp : 0 < p) (f : ℕ → ℚ)
    (cycle : ∀ᶠ n in atTop, f (n+p) = f n) :
    ∃ b : ℕ → ℚ, Function.Periodic b p ∧ ∀ᶠ n in atTop, f n = b n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp cycle
  refine ⟨fun n => f (n+N*p), ?_, eventually_atTop.mpr ⟨N,?_⟩⟩
  · intro n
    change f (n+p+N*p) = f (n+N*p)
    rw [show n+p+N*p = n+N*p+p by omega]
    exact hN _ (by have := Nat.le_mul_of_pos_right N hp; omega)
  · intro n hn
    have eq : ∀ k : ℕ, f (n+k*p) = f n := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc, hN _ (by omega), ih]
    exact (eq N).symm

theorem depthSpectrum {S I : Type*} [Finite S] (s : ℕ → S) (start : ℕ)
    (step : ∀ n ≥ start, ∀ m ≥ start, s n = s m → s (n+1) = s (m+1))
    (d : I → ℕ → ℤ) (offset : I → S → ℤ)
    (recurrence : ∀ i n, start ≤ n → d i (n+1) = 2 * d i n + offset i (s n))
    (diverge : ∀ i (c : ℚ), ∃ k, ∀ n ≥ k, c < (d i n : ℚ)) :
    ∃ p : ℕ, 0 < p ∧ (∀ᶠ n in atTop, s (n+p) = s n) ∧
      ∀ i, ∃ (r : ℚ) (b : ℕ → ℚ), 0 < r ∧ Function.Periodic b p ∧
        ∀ᶠ n in atTop, (d i n : ℚ) = r*2^n + b n := by
  obtain ⟨N,_,p,hp,hc,hi⟩ := finiteStateDepths s start step d offset recurrence diverge
  refine ⟨p,hp,eventually_atTop.mpr ⟨N,hc⟩,?_⟩
  intro i
  obtain ⟨r,hr,he⟩ := hi i
  obtain ⟨b,hb,ht⟩ := periodicExtension hp (fun n => (d i n : ℚ) - r*2^n)
    (eventually_atTop.mpr ⟨N,he⟩)
  refine ⟨r,b,hr,hb,?_⟩
  filter_upwards [ht] with n h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

theorem minorSpectrum {S I : Type*} [Finite S] (phase : ℕ → S)
    {p : ℕ} (hp : 0 < p) (cycle : ∀ᶠ n in atTop, phase (n+p) = phase n)
    (t : S → Finset I) (ht : ∀ s, (t s).Nonempty)
    (r a : S → I → ℚ) (d : ℕ → ℚ) (s C : ℚ)
    (least : ∀ᶠ n in atTop, ∃ i ∈ t (phase n),
      d n = r (phase n) i * 2^n + a (phase n) i ∧
      ∀ j ∈ t (phase n), d n ≤ r (phase n) j * 2^n + a (phase n) j)
    (bound : ∀ᶠ n in atTop, |d n - s*2^n| ≤ C) :
    ∃ b : ℕ → ℚ, Function.Periodic b p ∧ ∀ᶠ n in atTop, d n = s*2^n + b n := by
  obtain ⟨i,_,form⟩ := phaseMinimum phase t ht r a d least
  have cyc := boundedPhaseSlope phase p cycle (fun u => r u (i u))
    (fun u => a u (i u)) d s C form bound
  obtain ⟨b,hb,h⟩ := periodicExtension hp (fun n => d n - s*2^n) cyc
  refine ⟨b,hb,?_⟩
  filter_upwards [h] with n hn
  exact (sub_eq_iff_eq_add.mp hn).trans (add_comm _ _)

end Q473Plus.Exact
