import Q484.Curve.Commute

namespace Q484.Curve

theorem invariantFive_entries_of_swaps (M : Matrix (Fin 5) (Fin 5) ℚ)
    (h : ∀ u v i j : Fin 5, M (Equiv.swap u v i) (Equiv.swap u v j) = M i j)
    (i j : Fin 5) :
    M i j = if i = j then M 0 0 else M 0 1 := by
  split
  next hij =>
    subst j
    simpa using h 0 i 0 0
  next hij =>
    let p := Equiv.swap (0 : Fin 5) i
    have hp : p 0 = i := by simp [p]
    have hn : i ≠ p 1 := by
      rw [← hp]
      exact fun he => (by decide : (0 : Fin 5) ≠ 1) (p.injective he)
    have hf : Equiv.swap (p 1) j i = i := Equiv.swap_apply_of_ne_of_ne hn hij
    have hs := h (p 1) j i (p 1)
    rw [hf, Equiv.swap_apply_left] at hs
    have ht : M (p 0) (p 1) = M 0 1 := h 0 i 0 1
    rw [hp] at ht
    exact hs.trans ht

theorem two_outside (u v : Fin 5) :
    ∃ i j : Fin 5, i ≠ j ∧ Equiv.swap u v i = i ∧ Equiv.swap u v j = j := by
  revert u v
  decide

end Q484.Curve
