import Q484.Readout.CollectWords
import Q484.Readout.WordUnique

namespace Q484.Readout

variable {d : ℕ}

theorem wordIndex_sum (w : Σ n : ℕ, Fin n → Fin d) :
    (∑ i, wordIndex w i) = w.1 := by
  unfold wordIndex
  rw [Finset.sum_comm]
  simp

theorem collectWords_eq_wordCoefficient
    (a : (Σ n : ℕ, Fin n → Fin d) → ℂ) (k : Fin d → ℕ) :
    collectWords a k =
      wordCoefficient (fun u : Fin (∑ i, k i) → Fin d => a ⟨_,u⟩) k := by
  classical
  let e : (Fin (∑ i, k i) → Fin d) ↪ (Σ n : ℕ, Fin n → Fin d) :=
    ⟨fun u => ⟨_, u⟩, fun u v h => by simpa using h⟩
  unfold collectWords
  rw [tsum_subtype]
  refine (tsum_eq_sum (s := Finset.univ.map e) ?_).trans ?_
  · rintro ⟨n, u⟩ hn
    apply Set.indicator_of_notMem
    intro hm
    have he : wordIndex ⟨n, u⟩ = k := hm
    have hdeg : n = ∑ i, k i := by
      rw [← he, wordIndex_sum]
    subst n
    exact hn (Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩)

  · rw [Finset.sum_map, wordCoefficient]
    apply Finset.sum_congr rfl
    intro u _
    have hEu : e u = ⟨∑ i, k i, u⟩ := rfl
    rw [hEu]
    simp [Set.indicator]

end Q484.Readout



