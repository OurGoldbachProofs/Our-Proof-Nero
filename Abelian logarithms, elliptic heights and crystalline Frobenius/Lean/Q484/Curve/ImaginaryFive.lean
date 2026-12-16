import Q484.Curve.SwapInvariant
import Q484.Curve.Commute

namespace Q484.Curve

/-- The imaginary coefficient transforms by a sign. A transposition fixes
an ordered pair of distinct indices and a diagonal entry. If its sign is
negative both orbits vanish. Otherwise all transpositions preserve the
matrix and complex conjugation kills both coefficients. -/
theorem imaginaryFive_zero (M : Matrix (Fin 5) (Fin 5) ℚ)
    (h : ∀ p : Equiv.Perm (Fin 5), (∀ i j, M (p i) (p j) = M i j) ∨
      (∀ i j, M (p i) (p j) = -M i j))
    (c : Equiv.Perm (Fin 5)) (hc : ∀ i j, M (c i) (c j) = -M i j) :
    ∀ i j, M i j = 0 := by
  let N : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun i j => |M i j|
  have hn : ∀ p : Equiv.Perm (Fin 5), ∀ i j, N (p i) (p j) = N i j := by
    intro p i j
    change |M (p i) (p j)| = |M i j|
    rcases h p with hp | hp
    · rw [hp]
    · rw [hp,abs_neg]
  have hs : ∀ u v i j : Fin 5, M (Equiv.swap u v i) (Equiv.swap u v j) = M i j := by
    intro u v
    rcases h (Equiv.swap u v) with hp | hp
    · exact hp
    obtain ⟨x,y,hxy,hx,hy⟩ := two_outside u v
    have dx := hp x x
    have dy := hp x y
    rw [hx] at dx
    rw [hx,hy] at dy
    have hx0 : N x x = 0 := abs_eq_zero.mpr (show M x x = 0 by linarith)
    have hy0 : N x y = 0 := abs_eq_zero.mpr (show M x y = 0 by linarith)
    rw [invariantFive_entries N hn x x,if_pos rfl] at hx0
    rw [invariantFive_entries N hn x y,if_neg hxy] at hy0
    intro i j
    have hz : N i j = 0 := by rw [invariantFive_entries N hn i j,hx0,hy0,ite_self]
    have he : M i j = 0 := abs_eq_zero.mp hz
    rw [hp,he,neg_zero]
  intro i j
  have he := hc i j
  have eq : M (c i) (c j) = M i j := by
    rw [invariantFive_entries_of_swaps M hs (c i) (c j),invariantFive_entries_of_swaps M hs i j]
    simp only [c.injective.eq_iff]
  linarith

end Q484.Curve

