import Q484.Criterion.Prime

namespace Q484.Stopping

/-- Dyadic prime supply with a separate finite exclusion list. -/
def conditioningPool (n d : ℕ) (bad : Finset ℕ) : Finset ℕ :=
  ((Finset.Ioc (n / d) (2 * n / d)).filter Nat.Prime) \ bad

theorem conditioningPool_budget (n d k : ℕ) (bad : Finset ℕ)
    (h : k + bad.card < ((Finset.Ioc (n / d) (2 * n / d)).filter Nat.Prime).card) :
    k < (conditioningPool n d bad).card := by
  unfold conditioningPool
  have hl := Finset.le_card_sdiff bad
    ((Finset.Ioc (n / d) (2 * n / d)).filter Nat.Prime)
  omega

theorem conditioningPool_spec {n d p y q : ℕ} {bad : Finset ℕ}
    (hd : 0 < d) (hb : max p (2 * y) * d ≤ n)
    (hq : q ∈ conditioningPool n d bad) :
    q.Prime ∧ q ∉ bad ∧ p < q ∧ (∀ l : ℕ, l ≤ 2 * y → l < q) ∧
      n ≤ q * d ∧ q * d ≤ 2 * n := by
  obtain ⟨hq, hbad⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hq
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hi
  have hlarge := lt_of_le_of_lt ((Nat.le_div_iff_mul_le hd).mpr hb) hl
  exact ⟨hp, hbad, (max_lt_iff.mp hlarge).1,
    fun _ h => lt_of_le_of_lt h (max_lt_iff.mp hlarge).2,
    ((Nat.div_lt_iff_lt_mul hd).mp hl).le, (Nat.le_div_iff_mul_le hd).mp hu⟩

/-- L1222–1234. The sole counting input is the number of primes in the
dyadic interval before exclusions. -/
theorem conditioning_choice {ι : Type*} (labels : Finset ι) (z : ι → ℂ)
    (ε : ℝ) (n L w p y : ℕ) (bad : Finset ℕ)
    (hL : 0 < L) (hb : max p (2 * y) * L ^ w ≤ n)
    (hc : labels.card + bad.card <
      ((Finset.Ioc (n / L ^ w) (2 * n / L ^ w)).filter Nat.Prime).card)
    (he : 0 ≤ ε) (hs : 2 * ε * (2 * (n : ℝ)) * (2 * n) ≤ 1) :
    ∃ q : ℕ, q.Prime ∧ q ∉ bad ∧ p < q ∧ (∀ l : ℕ, l ≤ 2 * y → l < q) ∧
      n ≤ q * L ^ w ∧ q * L ^ w ≤ 2 * n ∧
      ∀ i ∈ labels, ∀ j : ℤ, ¬ (q : ℤ) ∣ j → ε ≤ ‖(j : ℂ) / q + z i‖ := by
  have hd := pow_pos hL w
  have bound : ∀ q ∈ conditioningPool n (L ^ w) bad, (q : ℝ) ≤ 2 * n := by
    intro q hq
    have hu := (conditioningPool_spec hd hb hq).2.2.2.2.2
    exact_mod_cast (Nat.le_trans (Nat.le_mul_of_pos_right q hd) hu)
  obtain ⟨q, hq, ha⟩ := Q484.Criterion.exists_avoiding_prime
    (conditioningPool n (L ^ w) bad) labels z ε
    (fun _ h => (conditioningPool_spec hd hb h).1)
    (by
      intro q hq r hr _
      apply le_trans _ hs
      have bq := bound q hq
      have br := bound r hr
      gcongr)
    (conditioningPool_budget _ _ _ _ hc)
  obtain ⟨hp, hx, hy, hz, hl, hu⟩ := conditioningPool_spec hd hb hq
  exact ⟨q, hp, hx, hy, hz, hl, hu, ha⟩

end Q484.Stopping

