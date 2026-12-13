import Slice

namespace E949.History
open E949.Ranked
noncomputable section
open scoped Classical

variable {ι α σ : Type} [Fintype ι] [LinearOrder α] [OrderBot α]
    (ht : ι → α) (pairRank : ι → ι → α)
    {p w : ι → ℚ} {j : ι}

def highMarker (p w : ι → ℚ) : Prop :=
  rank ht pairRank (nz (p+p-w)) < height ht w

theorem marker_top (high : highMarker ht pairRank p w) (k : ι)
    (top : height ht w ≤ ht k) : w k = 2 * p k := by
  by_contra neq
  have mem : k ∈ nz (p+p-w) := by
    apply mem_nz.mpr
    simp only [Pi.sub_apply,Pi.add_apply]
    intro h
    exact neq (by linarith)
  exact (not_lt_of_ge (top.trans (ht_le_rank ht pairRank mem))) high

theorem marker_pair (high : highMarker ht pairRank p w) (i k : ι)
    (bound : height ht w ≤ rank ht pairRank {i,k})
    (hi : w i ≠ 2*p i) : w k = 2*p k := by
  by_contra hk
  have sub : ({i,k} : Finset ι) ⊆ nz (p+p-w) := by
    intro t h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    apply mem_nz.mpr
    simp only [Pi.sub_apply,Pi.add_apply]
    intro he
    rcases h with rfl|rfl
    · exact hi (by linarith)
    · exact hk (by linarith)
  exact (not_lt_of_ge (bound.trans (rank_mono ht pairRank sub))) high

/-- The unsplit entries of an inherited initial point have amplitude twice
    its half-amplitude. This convention covers initial points and forks. -/
theorem mixed_high
    (matchJ : w j = p j) (pj : p j ≠ 0)
    (k : ι) (top : height ht w ≤ ht k) (wk : w k ≠ 0)
    (base : ι → ℚ) (scale amp : ℚ)
    (pcj : p j = scale * base j) (pck : p k = scale * base k)
    (wj : w j = 2 * amp * base j ∨
      ∃ j', w j' ≠ 0 ∧ p j' = 0 ∧ height ht w ≤ rank ht pairRank {j,j'})
    (wc : w k = amp * base k ∨ w k = 2 * amp * base k) :
    ¬ highMarker ht pairRank p w := by
  intro high
  have wt := marker_top ht pairRank high k top
  rcases wj with wj | ⟨j',wj',pj',bound⟩
  · have bj : base j ≠ 0 := fun h => pj (by rw [pcj,h,mul_zero])
    have bk : base k ≠ 0 := fun h => wk (by rw [wt,pck,h,mul_zero,mul_zero])
    have sj : scale = 2 * amp := mul_right_cancel₀ bj (pcj.symm.trans (matchJ.symm.trans wj))
    rw [pck,← mul_assoc] at wt
    have sn : scale ≠ 0 := fun h => pj (by rw [pcj,h,zero_mul])
    rcases wc with he | he
    · have sk : 2 * scale = amp := mul_right_cancel₀ bk (wt.symm.trans he)
      exact sn (by linarith)
    · have sk : 2 * scale = 2 * amp := mul_right_cancel₀ bk (wt.symm.trans he)
      exact sn (by linarith)
  · have hj : w j ≠ 2 * p j := fun he => pj (by linarith)
    exact wj' ((marker_pair ht pairRank high j j' bound hj).trans (by rw [pj',mul_zero]))

/-- If p omits the A side and w is mixed, its marked coordinate must lie
    in the original root. The two positions forcing root coverage are both
    in the support of the displacement w-p. -/
theorem pure_high
    (matchJ : w j = p j) (pj : p j ≠ 0) (xi zeta : ι)
    (zeroXi : p xi = 0) (wx : w xi ≠ 0) (wz : w zeta ≠ 0)
    (bound : height ht w ≤ rank ht pairRank {xi,zeta})
    (root : Prop) (privateCase : ¬ root → height ht w ≤ rank ht pairRank {xi,j})
    (covered : root → xi ∈ nz (w-p) → zeta ∈ nz (w-p) → False) :
    ¬ highMarker ht pairRank p w := by
  intro high
  have hx : w xi ≠ 2 * p xi := by simpa [zeroXi] using wx
  have hr : root := by
    by_contra hn
    have hj := marker_pair ht pairRank high xi j (privateCase hn) hx
    exact pj (by linarith)
  have hz := marker_pair ht pairRank high xi zeta bound hx
  apply covered hr
  · simpa [zeroXi] using wx
  · apply mem_nz.mpr
    rw [Pi.sub_apply]
    intro h
    exact wz (by linarith)

#print axioms mixed_high
#print axioms pure_high
end
end E949.History
