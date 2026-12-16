import Q484.Stopping.Groups

namespace Q484.Stopping

/- Lines 1248–1255. We may discard leftover primes because each block
already gives one distinct successful prime on the event considered. -/
theorem disjoint_prime_blocks {I : Type*} (s : Finset I) {t k : ℕ}
    (size : t * k ≤ s.card) :
    ∃ block : Fin t → Finset I,
      (∀ g, block g ⊆ s) ∧ (∀ g, (block g).card = k) ∧
      Pairwise (fun g h => Disjoint (block g) (block h)) := by
  classical
  have bound : Fintype.card (Fin t × Fin k) ≤ Fintype.card ↥s := by
    simpa using size
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le bound
  let row (g : Fin t) : Fin k ↪ I :=
    ⟨fun i => (e (g, i)).val, by
      intro i j h
      have eq : e (g, i) = e (g, j) := Subtype.ext h
      exact congrArg Prod.snd (e.injective eq)⟩
  refine ⟨fun g => Finset.univ.map (row g), ?_, ?_, ?_⟩
  · intro g i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact (e (g, j)).property
  · intro g
    simp
  · intro g h hne
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨l, _, he⟩ := Finset.mem_map.mp hj
    have eq : e (h, l) = e (g, j) := Subtype.ext he
    exact hne (congrArg Prod.fst (e.injective eq)).symm

theorem partition_success_lower {I : Type*} (s : Finset I) {t k : ℕ}
    (size : t * k ≤ s.card) (p : I → ℝ) (hp : ∀ i, p i ≤ 1)
    {b x : ℝ} (lower : ∀ i ∈ s, b ≤ p i)
    (h0 : 0 ≤ x) (h1 : x ≤ 1) (hx : x ≤ k * b) :
    ∃ block : Fin t → Finset I,
      (∀ g, block g ⊆ s) ∧ (∀ g, (block g).card = k) ∧
      Pairwise (fun g h => Disjoint (block g) (block h)) ∧
      (x / 2) ^ t ≤ ∏ g, (1 - ∏ i ∈ block g, (1 - p i)) := by
  obtain ⟨block, sub, card, disj⟩ := disjoint_prime_blocks s size
  refine ⟨block, sub, card, disj, ?_⟩
  have mass : ∀ g ∈ (Finset.univ : Finset (Fin t)), x ≤ ∑ i ∈ block g, p i := by
    intro g _
    calc
      x ≤ k * b := hx
      _ = ∑ _i ∈ block g, b := by simp [card]
      _ ≤ _ := Finset.sum_le_sum (fun i hi => lower i (sub g hi))
  simpa using group_success_lower Finset.univ block p hp h0 h1 mass

end Q484.Stopping
