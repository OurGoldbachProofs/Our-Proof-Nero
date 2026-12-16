import Q484.Smooth.GridWitness

namespace Q484.Smooth

set_option maxHeartbeats 1600000 in
theorem gridStream {Ξ I K T : Type*} [Field K] [Fintype I] [DecidableEq I]
    {k m N : ℕ} [NeZero N] (hm : 0 < m)
    (window : T → ℤ → Prop)
    (encode : T → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (Z : Ξ → Matrix I I K) (τ : K →+* ℂ)
    (ideal : T → ℤ → Matrix I I ℂ) (R : T → ℤ → ℕ) (ε ρ δ : ℝ)
    (hu : ∀ t u, window t u → u.natAbs < m^k)
    (hR : ∀ t u, window t u → (R t u : ℝ) ≤ ρ * N)
    (hε : ε ≤ δ)
    (h : ∀ t u, window t u → ∀ d : Fin k → ℤ,
      (∀ j i, (digitFactor m (d j) j i).natAbs ≤ m) →
      u = (∑ j, ∏ i, digitFactor m (d j) j i) →
      ∃ M : Matrix I I ℂ, (ideal t u - M).rank * N ≤ R t u ∧
        ∀ i j, ‖M i j - τ (((digitLetters m d).map (fun l => Z (encode t l))).prod i j)‖ ≤ ε) :
    ∃ digits : T → ℤ → List Ξ, ∃ E : T → ℤ → Matrix I I ℂ,
      (∀ t u, window t u → ((ideal t u - E t u).rank : ℝ) ≤ ρ) ∧
      (∀ t u, window t u → ∀ i j, ‖E t u i j - τ (((digits t u).map Z).prod i j)‖ ≤ δ) ∧
      (∀ t u, (digits t u).length ≤ k * (3 * 2^k)) ∧
      (∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m l ∧ encode t l = a) ∧
      ∀ t u, window t u → ∃ d : Fin k → ℤ,
        (∀ j i, (digitFactor m (d j) j i).natAbs ≤ m) ∧
        u = (∑ j, ∏ i, digitFactor m (d j) j i) ∧
        digits t u = (digitLetters m d).map (encode t) := by
  classical
  have step (t : T) (u : ℤ) : ∃ v : List Ξ, ∃ E : Matrix I I ℂ,
      (window t u → ((ideal t u - E).rank : ℝ) ≤ ρ) ∧
      (window t u → ∀ i j, ‖E i j - τ ((v.map Z).prod i j)‖ ≤ δ) ∧
      v.length ≤ k * (3 * 2^k) ∧
      (∀ a ∈ v, ∃ l, boundedLetter m l ∧ encode t l = a) ∧
      (window t u → ∃ d : Fin k → ℤ,
        (∀ j i, (digitFactor m (d j) j i).natAbs ≤ m) ∧
        u = (∑ j, ∏ i, digitFactor m (d j) j i) ∧ v = (digitLetters m d).map (encode t)) := by
    by_cases ht : window t u
    · obtain ⟨d,_,hd,he⟩ := digitWord hm u (hu t u ht)
      obtain ⟨E,hr,he'⟩ := h t u ht d hd he
      refine ⟨(digitLetters m d).map (encode t), E, fun _ => ?_, fun _ i j => ?_,
        by simp [digitLetters_length], ?_, fun _ => ⟨d,hd,he,rfl⟩⟩
      · apply le_of_mul_le_mul_right _ (show (0 : ℝ) < N by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
        refine le_trans ?_ (hR t u ht)
        exact_mod_cast hr
      · simpa only [List.map_map, Function.comp_def] using (he' i j).trans hε
      · intro a ha
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
        exact ⟨l,digitLetters_bounded d hd l hl,rfl⟩
    · exact ⟨[],0,by simp [ht]⟩
  choose digits E hr he hl ha hd using step
  exact ⟨digits,E,hr,he,hl,ha,hd⟩

end Q484.Smooth

