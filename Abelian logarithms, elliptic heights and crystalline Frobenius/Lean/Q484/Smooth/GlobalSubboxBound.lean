import Q484.Corners.JetBoxes

namespace Q484.Smooth
open Q484.Corners
variable {α β : Type} {d k N J : ℕ}
  (e : Fin k ≃ α × β × Fin d) (side : ℕ)

def subboxOrigin (p : (α × β → JetIndex d J) × (Fin k → Fin N)) (j : α × β × Fin d) : ℤ :=
  jetOrigin N e p.1 (e.symm j) + ((p.2 (e.symm j)).val : ℤ) -
    (((p.2 (e.symm j)).val % side : ℕ) : ℤ)

def subboxOffset (p : (α × β → JetIndex d J) × (Fin k → Fin N)) (j : α × β × Fin d) : ℤ :=
  (((p.2 (e.symm j)).val % side : ℕ) : ℤ)

theorem subboxOffset_bound (h : 0 < side)
    (p : (α × β → JetIndex d J) × (Fin k → Fin N)) (j : α × β × Fin d) :
    (subboxOffset e side p j).natAbs < side := by
  unfold subboxOffset
  simpa only [Int.natAbs_natCast] using Nat.mod_lt (p.2 (e.symm j)).val h

theorem subboxOrigin_range (p : (α × β → JetIndex d J) × (Fin k → Fin N))
    (j : α × β × Fin d) :
    0 ≤ subboxOrigin e side p j ∧ subboxOrigin e side p j < (N : ℤ) * J := by
  let x := p.1 (j.1,j.2.1)
  have hx : x.val j.2.2 < J := lt_of_le_of_lt (Finset.single_le_sum
    (f := x.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j.2.2)) x.property
  have ht := Nat.mul_le_mul_left N (show x.val j.2.2 + 1 ≤ J from hx)
  rw [Nat.mul_succ] at ht
  have hi := (p.2 (e.symm j)).isLt
  have hn := Nat.mod_le (p.2 (e.symm j)).val side
  simp only [subboxOrigin,jetOrigin,Equiv.apply_symm_apply]
  change 0 ≤ (N : ℤ) * x.val j.2.2 + _ - _ ∧
    (N : ℤ) * x.val j.2.2 + _ - _ < _
  have ht₁ : (N : ℤ) * x.val j.2.2 + N ≤ (N : ℤ) * J := by exact_mod_cast ht
  have hnn : 0 ≤ (N : ℤ) * x.val j.2.2 := by positivity
  omega

theorem subboxOrigin_bound (p : (α × β → JetIndex d J) × (Fin k → Fin N))
    (j : α × β × Fin d) :
    ‖(subboxOrigin e side p j : ℂ)‖ ≤ (N : ℝ) * J := by
  obtain ⟨hn,ht⟩ := subboxOrigin_range e side p j
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by exact_mod_cast hn)]
  exact_mod_cast ht.le

end Q484.Smooth



