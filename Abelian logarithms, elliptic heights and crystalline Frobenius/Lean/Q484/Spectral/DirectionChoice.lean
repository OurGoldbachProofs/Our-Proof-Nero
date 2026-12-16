import Mathlib

namespace Q484.Spectral

variable {D : Type*} [MeasurableSpace D] {r : ℕ}

/-- Keep the current maximizer on ties. Carrying measurability of the
selected value through the induction avoids a separate composition lemma. -/
theorem directionChoice_value (G : D → Fin r → ℝ)
    (hG : ∀ j, Measurable (fun d => G d j)) (s : Finset (Fin r)) (hs : s.Nonempty) :
    ∃ i : D → Fin r, Measurable i ∧ Measurable (fun d => G d (i d)) ∧
      (∀ d, i d ∈ s) ∧ ∀ d j, j ∈ s → G d j ≤ G d (i d) := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert j s _ ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨i, hi, hv, hm, hb⟩ := ih hn
      refine ⟨fun d => if G d j ≤ G d (i d) then i d else j,
        hi.ite (measurableSet_le (hG j) hv) measurable_const, ?_, ?_, ?_⟩
      · have he : (fun d => G d (if G d j ≤ G d (i d) then i d else j)) =
            fun d => if G d j ≤ G d (i d) then G d (i d) else G d j := by
          funext d
          split <;> rfl
        rw [he]
        exact hv.ite (measurableSet_le (hG j) hv) (hG j)
      · intro d
        change (if G d j ≤ G d (i d) then i d else j) ∈ insert j s
        split
        · exact Finset.mem_insert_of_mem (hm d)
        · exact Finset.mem_insert_self _ _
      · intro d k hk
        change G d k ≤ G d (if G d j ≤ G d (i d) then i d else j)
        rcases Finset.mem_insert.mp hk with rfl | hk
        · split
          · assumption
          · exact le_rfl
        · split
          · exact hb d k hk
          · exact (hb d k hk).trans (le_of_not_ge (by assumption))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      exact ⟨fun _ => j, measurable_const, hG j, by simp, by simp⟩

theorem directionChoice (G : D → Fin r → ℝ)
    (hG : ∀ j, Measurable (fun d => G d j)) (s : Finset (Fin r)) (hs : s.Nonempty) :
    ∃ i : D → Fin r, Measurable i ∧ (∀ d, i d ∈ s) ∧
      ∀ d j, j ∈ s → G d j ≤ G d (i d) := by
  obtain ⟨i, hi, _, hm, hb⟩ := directionChoice_value G hG s hs
  exact ⟨i, hi, hm, hb⟩

end Q484.Spectral
