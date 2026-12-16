import Q484.Stopping.VectorDetect
import Q484.Criterion.Average

namespace Q484.Stopping

open MvPolynomial Filter Finset
open scoped Classical

/-- L1245–1253. Double averaging with counts, avoiding division and rounding.
The number m is a lower bound for successful complements per moving row. -/
theorem common_complement_count {G I C : Type*}
    (s : Finset G) (t : Finset I) (u : Finset C) (m : ℕ)
    (R : G → I → Prop) (E : G → C → Prop)
    (ht : t.Nonempty) (hu : u.Nonempty)
    (hm : ∀ i ∈ t, s.card ≤ 2 * (s.filter (fun g => R g i)).card)
    (he : ∀ g ∈ s, t.card ≤ 4 * (t.filter (R g)).card →
      m ≤ (u.filter (E g)).card) :
    ∃ c ∈ u, s.card * m ≤ 3 * (u.card * (s.filter (fun g => E g c)).card) := by
  let a := s.filter (fun g => t.card ≤ 4 * (t.filter (R g)).card)
  have ha : s.card ≤ 3 * a.card := Criterion.many_move s t ht R hm
  have hb : a.card * m ≤ ∑ g ∈ a, (u.filter (E g)).card := by
    have h : (∑ _g ∈ a, m) ≤ ∑ g ∈ a, (u.filter (E g)).card := by
      apply sum_le_sum
      intro g hg
      exact he g (mem_filter.mp hg).1 (mem_filter.mp hg).2
    simpa only [sum_const, smul_eq_mul] using h
  obtain ⟨c, hc, hcol⟩ := Criterion.exists_column a u hu E
  have hsub : (a.filter (fun g => E g c)).card ≤ (s.filter (fun g => E g c)).card := by
    apply card_le_card
    intro g hg
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hg).1).1, (mem_filter.mp hg).2⟩
  refine ⟨c, hc, ?_⟩
  calc
    _ ≤ 3 * a.card * m := Nat.mul_le_mul_right _ ha
    _ = 3 * (a.card * m) := Nat.mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (hb.trans (hcol.trans (Nat.mul_le_mul_left _ hsub)))

/-- L1240–1253. The prime and complement estimates are required only for
each fixed nonsingular integral test. The strict upper bound is the
quantitative criterion on a single complement, with denominators cleared. -/
theorem eventual_invariance_of_counts {σ K V ι α : Type*} [Finite σ]
    [Field K] [CharZero K] [AddCommGroup V] [Module K V] [Fintype ι]
    (D : MvPolynomial σ K) (hD : D ≠ 0) (d : ℕ) (p : ι → MvPolynomial σ K)
    (hp : ∀ i, (p i).totalDegree ≤ d) (T : ι → V →ₗ[K] V)
    (l : Filter α) (W : α → Submodule K V)
    {G I C : α → Type*} (s : ∀ n, Finset (G n)) (u : ∀ n, Finset (C n))
    (m : α → ℕ) (E : ∀ n, G n → C n → Prop)
    (R : ∀ n, G n → I n → Prop)
    (tests : ∀ b : σ → ℤ, eval (fun j => (b j : K)) D ≠ 0 →
      ∀ᶠ n in l, (∃ v ∈ W n, (∑ i, eval (fun j => (b j : K)) (p i) • T i v) ∉ W n) →
        ∃ t : Finset (I n), t.Nonempty ∧
          (∀ i ∈ t, (s n).card ≤ 2 * ((s n).filter (fun g => R n g i)).card) ∧
          (∀ g ∈ s n, t.card ≤ 4 * (t.filter (R n g)).card →
            m n ≤ ((u n).filter (E n g)).card))
    (upper : ∀ᶠ n in l, (u n).Nonempty ∧ ∀ c ∈ u n,
      3 * ((u n).card * ((s n).filter (fun g => E n g c)).card) < (s n).card * m n) :
    ∀ᶠ n in l, ∀ v ∈ W n, ∀ x : σ → K, (∑ i, eval x (p i) • T i v) ∈ W n := by
  by_contra h
  have fail : ∃ᶠ n in l, ∃ v ∈ W n, ∃ x : σ → K,
      (∑ i, eval x (p i) • T i v) ∉ W n := by
    simpa only [Filter.Frequently, not_exists, not_and, not_not] using h
  obtain ⟨b, hb, hf⟩ := frequently_fixed_invariance_test D hD d p hp T l W fail
  obtain ⟨n, hn, htest, hu, hupper⟩ := (hf.and_eventually ((tests b hb).and upper)).exists
  obtain ⟨t, ht, hm, he⟩ := htest hn
  obtain ⟨c, hc, hcount⟩ := common_complement_count (s n) t (u n) (m n)
    (R n) (E n) ht hu hm he
  exact (hupper c hc).not_ge hcount

end Q484.Stopping
