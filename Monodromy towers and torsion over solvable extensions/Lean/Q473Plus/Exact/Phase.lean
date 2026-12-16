import Q473Plus.Exact.Minors

namespace Q473Plus.Exact
open Filter

theorem phaseMinimum {S I : Type*} [Finite S] (phase : ℕ → S)
    (t : S → Finset I) (ht : ∀ s, (t s).Nonempty)
    (r a : S → I → ℚ) (d : ℕ → ℚ)
    (least : ∀ᶠ n in atTop, ∃ i ∈ t (phase n),
      d n = r (phase n) i * 2^n + a (phase n) i ∧
      ∀ j ∈ t (phase n), d n ≤ r (phase n) j * 2^n + a (phase n) j) :
    ∃ i : S → I, (∀ s, i s ∈ t s ∧ ∀ j ∈ t s, r s (i s) ≤ r s j) ∧
      ∀ᶠ n in atTop, d n = r (phase n) (i (phase n)) * 2^n +
        a (phase n) (i (phase n)) := by
  choose i hi hr he using fun s => leastExponent (t s) (ht s) (r s) (a s)
  refine ⟨i,fun s => ⟨hi s,hr s⟩,?_⟩
  filter_upwards [least, eventually_all.mpr he] with n hn h
  obtain ⟨j,hj,hj',hb⟩ := hn
  exact le_antisymm (hb _ (hi _)) ((h _ j hj).trans_eq hj'.symm)

theorem boundedPhaseSlope {S : Type*} [Finite S] (phase : ℕ → S)
    (p : ℕ) (cycle : ∀ᶠ n in atTop, phase (n+p) = phase n)
    (r a : S → ℚ) (d : ℕ → ℚ) (s C : ℚ)
    (form : ∀ᶠ n in atTop, d n = r (phase n)*2^n + a (phase n))
    (bound : ∀ᶠ n in atTop, |d n - s*2^n| ≤ C) :
    ∀ᶠ n in atTop, d (n+p) - s*2^(n+p) = d n - s*2^n := by
  have unique (i : S) : ∀ᶠ n : ℕ in atTop,
      |r i * 2^n + a i - s*2^n| ≤ C → r i = s := by
    rcases lt_trichotomy (r i) s with h | h | h
    · filter_upwards [compareExponents h (a i+C) 0] with n hn
      intro hb
      linarith [(abs_le.mp hb).1]
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [compareExponents h C (a i)] with n hn
      intro hb
      linarith [(abs_le.mp hb).2]
  obtain ⟨N,hN⟩ := eventually_atTop.mp form
  filter_upwards [eventually_ge_atTop N,cycle,bound,eventually_all.mpr unique]
    with n hn hc hb hu
  rw [hN n hn] at hb
  have eq := hu (phase n) hb
  rw [hN (n+p) (by omega), hN n hn, hc, eq]
  ring

theorem invariantFactorLaw (p : ℕ) (d e : ℕ → ℚ) (r s : ℚ)
    (hd : ∀ᶠ n in atTop, d (n+p) - r*2^(n+p) = d n - r*2^n)
    (he : ∀ᶠ n in atTop, e (n+p) - s*2^(n+p) = e n - s*2^n) :
    ∀ᶠ n in atTop, (d (n+p) - e (n+p)) - (r-s)*2^(n+p) =
      (d n - e n) - (r-s)*2^n := by
  filter_upwards [hd,he] with n h k
  linarith only [h,k]

end Q473Plus.Exact
