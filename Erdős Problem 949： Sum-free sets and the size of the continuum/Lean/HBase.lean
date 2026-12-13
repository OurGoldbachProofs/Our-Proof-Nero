import HistoryHigh

namespace E949.History
open E949.Ranked
open scoped Classical
variable {ι α : Type} [Fintype ι] [LinearOrder α] [OrderBot α]
    (ht : ι → α) (rk : ι → ι → α) {p w : ι → ℚ} {j : ι}

theorem marker_same_height (high : highMarker ht rk p w) :
    height ht p = height ht w := by
  have small : rank ht rk (nz (p+p-w)) < height ht w := high
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    by_contra! h
    have e := marker_top ht rk high i h.le
    have hw : w i ≠ 0 := e.symm ▸ mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) (mem_nz.mp hi)
    exact h.not_ge (Finset.le_sup (f := ht) (mem_nz.mpr hw))
  · have bound : height ht w ≤ max (height ht p) (rank ht rk (nz (p+p-w))) := by
      apply Finset.sup_le
      intro i hi
      by_cases hp : p i = 0
      · have nonzero : i ∈ nz (p+p-w) := by
          have hw := mem_nz.mp hi
          simpa [hp] using hw
        exact (ht_le_rank ht rk nonzero).trans (le_max_right _ _)
      · have h : ht i ≤ height ht p := Finset.le_sup (f := ht) (mem_nz.mpr hp)
        exact h.trans (le_max_left _ _)
    exact (le_max_iff.mp bound).resolve_right small.not_ge

theorem mixed_pure_high (matchJ : w j = p j) (pj : p j ≠ 0)
    (xi : ι) (px : p xi ≠ 0) (wx : w xi = 0)
    (bound : height ht p ≤ rank ht rk {xi,j}) :
    ¬ highMarker ht rk p w := by
  intro high
  rw [marker_same_height ht rk high] at bound
  have ne : w xi ≠ 2*p xi := by rw [wx]; exact (mul_ne_zero (by norm_num) px).symm
  have he := marker_pair ht rk high xi j bound ne
  exact pj (by linarith)

theorem pure_left_high (k : ι) (pk : p k = 0) (wk : w k ≠ 0)
    (top : height ht w ≤ ht k) : ¬ highMarker ht rk p w := by
  intro high
  exact wk ((marker_top ht rk high k top).trans (by rw [pk,mul_zero]))

#print axioms marker_same_height
#print axioms mixed_pure_high
#print axioms pure_left_high
end E949.History
