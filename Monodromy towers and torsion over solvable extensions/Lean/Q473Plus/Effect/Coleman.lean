import Q473.Polar.Bridge

namespace Q473Plus.Effect.Coleman

open Q473.Polar

def eligible (P : ℕ) : Finset ℕ :=
  (Finset.range (P + 1)).filter fun p => p.Prime ∧ p % 4 = 1

theorem enough (C : ℕ) : ∃ P : ℕ, C + 1 ≤ (eligible P).card := by
  obtain ⟨p, P, hinj, hp, hfour, hbound, _⟩ := exists_polar_primes C
  refine ⟨P, ?_⟩
  have hsub : Finset.univ.image p ⊆ eligible P := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound j)),
      hp j, hfour j⟩
  simpa only [Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin] using Finset.card_le_card hsub

/-- Scan the prime counting function, independently of any chosen variety. -/
def primeCutoff (C : ℕ) : ℕ := Nat.find (enough C)

theorem marks (C : ℕ) :
    ∃ s : Fin (C + 1) → PolarPrime (primeCutoff C),
      1 ≤ primeCutoff C ∧ Function.Injective (fun j => (s j).p) := by
  have h : C + 1 ≤ Fintype.card ↥(eligible (primeCutoff C)) := by
    rw [Fintype.card_coe]
    exact Nat.find_spec (enough C)
  let e : Fin (C + 1) ↪ ↥(eligible (primeCutoff C)) :=
    (Fin.castLEEmb h).trans (Fintype.equivFin _).symm.toEmbedding
  have hs (j : Fin (C + 1)) := Finset.mem_filter.mp (e j).property
  have hb (j : Fin (C + 1)) : (e j).val ≤ primeCutoff C :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (hs j).1)
  choose a c ha hc using fun j => exists_polar_coefficients (hs j).2.1 (hs j).2.2
  exact ⟨fun j => ⟨(e j).val, (hs j).2.1, (hs j).2.2, hb j, a j, c j, ha j, hc j⟩,
    (hs 0).2.1.pos.trans_le (hb 0), fun _ _ he => e.injective (Subtype.ext he)⟩

def delta (m C : ℕ) : ℕ :=
  (2 * m * primeCutoff C ^ (4 * (4 * m ^ 2 - 1))) ^ (4 * m ^ 2)

def geometricBound (pointCount : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ :=
  delta (8 * g) (pointCount (8 * g) (d * 3 ^ (16 * g ^ 4)))

/-- The numerical deduction after Hadamard, with squared lengths. -/
theorem disc_le_of_short_vectors {m C rank disc : ℕ} (hm : 0 < m)
    (hcap : rank ≤ 4 * m ^ 2) {r : ℝ} (hr : 0 ≤ r)
    (hshort : r ≤ ((primeCutoff C : ℝ) ^ 2) ^ (4 * m ^ 2 - 1) * Real.sqrt (2 * m))
    (hadamard : (disc : ℝ) ≤ (r ^ 2) ^ rank) : disc ≤ delta m C := by
  have hp := (marks C).choose_spec.1
  have hs : r ^ 2 ≤ ((2 * m * primeCutoff C ^ (4 * (4 * m ^ 2 - 1)) : ℕ) : ℝ) := by
    refine (pow_le_pow_left₀ hr hshort 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rw [← pow_mul (primeCutoff C : ℝ) 2 (4 * m ^ 2 - 1), ← pow_mul, show 2 * (4 * m ^ 2 - 1) * 2 = 4 * (4 * m ^ 2 - 1) by ring, mul_comm]
  have hbase : 1 ≤ 2 * m * primeCutoff C ^ (4 * (4 * m ^ 2 - 1)) :=
    Nat.mul_pos (Nat.mul_pos (by decide) hm) (pow_pos hp _)
  have hd := hadamard.trans (pow_le_pow_left₀ (sq_nonneg r) hs rank)
  exact (show disc ≤ (2 * m * primeCutoff C ^ (4 * (4 * m ^ 2 - 1))) ^ rank
    by exact_mod_cast hd).trans (pow_le_pow_right₀ hbase hcap)



theorem disc_le_of_marked_intersections {V Y : Type*} [NormedAddCommGroup V]
    [Module ℚ V] [FiniteDimensional ℚ V] [Finite Y] {L : AddSubgroup V}
    {m C rank disc : ℕ} (hm : 0 < m) (hcard : Nat.card Y ≤ C)
    (μ : ℕ → ℝ) (hrank : 0 < rank) (hcap : rank ≤ 4 * m ^ 2)
    (first : μ 1 ≤ Real.sqrt (2 * m)) (last : 0 ≤ μ rank)
    (minima : ∀ k : ℕ, 1 ≤ k → k < rank → μ k < μ (k + 1) →
      MinimaRanks L k (μ k) (μ (k + 1)))
    (construct : ∀ k : ℕ, 1 ≤ k → k < rank →
      (primeCutoff C : ℝ) ^ 2 * max (μ k) (Real.sqrt (2 * m)) < μ (k + 1) →
      Nonempty (MarkedIntersections Y L k (primeCutoff C) (μ k)))
    (hadamard : (disc : ℝ) ≤ (μ rank ^ 2) ^ rank) :
    disc ≤ delta m C := by
  obtain ⟨s, hp, hinj⟩ := marks C
  exact disc_le_of_short_vectors hm hcap last
    (uniform_minimum_of_marked_intersections hcard μ hrank hcap
      (Real.sqrt_nonneg _) first minima s hp hinj construct) hadamard

end Q473Plus.Effect.Coleman


