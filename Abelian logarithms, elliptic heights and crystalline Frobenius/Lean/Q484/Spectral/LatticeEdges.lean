import Q484.Spectral.SweepOrder

namespace Q484.Spectral
noncomputable section
open scoped Classical

variable {r R n : ℕ} {A : Type} (P : A → FixedPorts r R)

abbrev LatticeEdge := Σ a : A, Fin (R^3) × ↥(reachedChecks R (P a).sites) × ↥(P a).sites

variable {P} {g : Fin r → ℝ} (c : PortChoice P g)
    (seq : Fin n ≃ SweepNode P) (e : LatticeEdge P)

def edgeCheckNode : SweepNode P := sweepCheckNode e.2.1 e.1 e.2.2.1

def edgeSupplied : Prop := ∃ o : Fin r → Fin R, e.2.2.1.val = checkAt e.2.2.2.val o

def edgeCellNode (h : edgeSupplied e) : SweepNode P :=
  sweepCellNode e.2.1 (Classical.choose h)

def latticeStart : ℕ :=
  if e.2.2.2.val = c.star e.1 then (seq.symm (edgeCheckNode e)).val + 1
  else if h : edgeSupplied e then (seq.symm (edgeCellNode e h)).val + 1 else 0

def latticeStop : ℕ :=
  if e.2.2.2.val = c.star e.1 then
    if h : edgeSupplied e then (seq.symm (edgeCellNode e h)).val + 1 else n+1
  else (seq.symm (edgeCheckNode e)).val + 1

theorem edgeCellNode_eq (h : edgeSupplied e) (o : Fin r → Fin R)
    (ho : e.2.2.1.val = checkAt e.2.2.2.val o) :
    edgeCellNode e h = sweepCellNode e.2.1 o := by
  have he := (Classical.choose_spec h).symm.trans ho
  have hc : Classical.choose h = o := by
    funext i
    exact Fin.ext (Nat.add_right_cancel (congrFun he i))
  unfold edgeCellNode
  rw [hc]

theorem latticeStart_lt_stop
    (ord : ∀ u v, SweepEdge c u v → seq.symm u < seq.symm v) :
    latticeStart c seq e < latticeStop c seq e := by
  unfold latticeStart latticeStop
  by_cases hj : e.2.2.2.val = c.star e.1
  · rw [if_pos hj, if_pos hj]
    by_cases h : edgeSupplied e
    · rw [dif_pos h]
      apply Nat.succ_lt_succ
      apply ord
      exact SweepEdge.input e.2.1 (Classical.choose h) e.1 e.2.2.1
        (by rw [← hj]; exact Classical.choose_spec h)
    · rw [dif_neg h]
      exact Nat.succ_lt_succ (seq.symm (edgeCheckNode e)).isLt
  · rw [if_neg hj, if_neg hj]
    by_cases h : edgeSupplied e
    · rw [dif_pos h]
      apply Nat.succ_lt_succ
      apply ord
      exact SweepEdge.output e.2.1 (Classical.choose h) e.1 e.2.2.1 e.2.2.2.val
        e.2.2.2.property hj (Classical.choose_spec h)
    · rw [dif_neg h]
      exact Nat.zero_lt_succ _

theorem latticeStop_le : latticeStop c seq e ≤ n+1 := by
  unfold latticeStop
  split_ifs <;> omega

theorem edgeFree_iff :
    e.2.2.1.val ∈ freeChecks R (P e.1).sites e.2.2.2.val ↔ ¬ edgeSupplied e := by
  simp only [freeChecks, Finset.mem_sdiff, e.2.2.1.property, true_and, suppliedChecks,
    Finset.mem_image, Finset.mem_univ, edgeSupplied, eq_comm]

theorem latticeStart_zero :
    latticeStart c seq e = 0 ↔ e.2.2.2.val ≠ c.star e.1 ∧
      e.2.2.1.val ∈ freeChecks R (P e.1).sites e.2.2.2.val := by
  rw [edgeFree_iff]
  unfold latticeStart
  split_ifs <;> simp_all

theorem latticeStop_last :
    latticeStop c seq e = n+1 ↔ e.2.2.2.val = c.star e.1 ∧
      e.2.2.1.val ∈ freeChecks R (P e.1).sites e.2.2.2.val := by
  rw [edgeFree_iff]
  unfold latticeStop
  split_ifs <;> simp_all <;> omega

end
end Q484.Spectral
