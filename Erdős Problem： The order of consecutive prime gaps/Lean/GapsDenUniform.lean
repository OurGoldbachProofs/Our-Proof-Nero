import GapsDenSuccess
open Finset Filter
open scoped Classical
namespace Gaps.Density

theorem uniform_density {R α : ℝ}
    (h : ∀ π : Equiv.Perm (Fin 3), ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c * N / Real.log N ≤ (((Ioc N (2*N)).filter (Good R π (c * Real.log N) (α * Real.log N))).card : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ π : Equiv.Perm (Fin 3),
      c * N / Real.log N ≤ (((Ioc N (2*N)).filter (Good R π (c * Real.log N) (α * Real.log N))).card : ℝ) := by
  choose c hc he using h
  obtain ⟨σ,_,hs⟩ := exists_min_image univ c univ_nonempty
  refine ⟨c σ,hc σ,?_⟩
  filter_upwards [eventually_all.mpr he,eventually_ge_atTop 1] with N hN h1
  intro π
  have le := hs π (mem_univ _)
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast h1)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg N)) hl).trans
    ((hN π).trans ?_)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨inI,d,realizes,ord,sep,lo,hi⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨inI,d,realizes,ord,sep,
    fun i => lt_of_le_of_lt (mul_le_mul_of_nonneg_right le hl) (lo i),hi⟩
#print axioms uniform_density
end Gaps.Density
