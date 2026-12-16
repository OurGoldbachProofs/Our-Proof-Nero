import Q484.Spectral.LatticeCellPorts
import Q484.Spectral.SweepEvaluate
import Q484.Spectral.LatticeCellStage
import Q484.Spectral.LatticeEdgeWords

namespace Q484.Spectral
noncomputable section
open scoped Classical

variable {r R n : ℕ} {A : Type} {P : A → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
  (w : ∀ i : Fin n, nodeDraw (latticeStop c seq) (fun e => ZMod (P e.1).m) i)
  (a : A) (k : Fin (R ^ 3))

def latticeCellDrawAt (o : Fin r → Fin R) : Equiv.Perm (ZMod (P a).m) :=
  (w (seq.symm (sweepCellNode k o))).1 (latticeCellInputEdge c seq k o a)

/-- Read the permutation at the receiving cell. A free distinguished
port leaves the network without passing through a cell. -/
def latticeCellPerm (y : ↥(reachedChecks R (P a).sites)) : Equiv.Perm (ZMod (P a).m) :=
  if h : ∃ o : Fin r → Fin R, y.val = checkAt (c.star a) o then
    latticeCellDrawAt c seq w a k (Classical.choose h)
  else Equiv.refl _

theorem latticeCellPerm_cell (o : Fin r → Fin R) :
    latticeCellPerm c seq w a k (cellCheck (c.mem a) o) =
      (w (seq.symm (sweepCellNode k o))).1 (latticeCellInputEdge c seq k o a) := by
  have h : ∃ b : Fin r → Fin R, (cellCheck (c.mem a) o).val = checkAt (c.star a) b :=
    ⟨o,rfl⟩
  have he : Classical.choose h = o := by
    funext i
    exact Fin.ext (Nat.add_right_cancel (congrFun (Classical.choose_spec h).symm i))
  rw [latticeCellPerm, dif_pos h]
  exact congrArg (latticeCellDrawAt c seq w a k) he

theorem latticeCellPerm_free (y : ↥(reachedChecks R (P a).sites))
    (hy : y.val ∈ freeChecks R (P a).sites (c.star a)) :
    latticeCellPerm c seq w a k y = Equiv.refl _ := by
  have hn : ¬ ∃ o : Fin r → Fin R, y.val = checkAt (c.star a) o := by
    rintro ⟨o,ho⟩
    exact False.elim ((Finset.mem_sdiff.mp hy).2
      (Finset.mem_image.mpr ⟨o, Finset.mem_univ _, ho.symm⟩))
  rw [latticeCellPerm, dif_neg hn]

theorem latticeCellPerm_word (o : Fin r → Fin R)
    (x : (e : nodeInputs (latticeStop c seq) (seq.symm (sweepCellNode k o))) →
      ZMod (P e.val.1).m) :
    (latticeCellInputWords c seq k o).symm
      (legPerm (w (seq.symm (sweepCellNode k o))).1 x) =
      fun b => latticeCellPerm c seq w b k (cellCheck (c.mem b) o)
        ((latticeCellInputWords c seq k o).symm x b) := by
  funext b
  rw [latticeCellPerm_cell]
  rfl

theorem latticeCellReindex_draw (o : Fin r → Fin R) (f : latticeEdgeAssignment P)
    (V : Matrix (cellRows c) (∀ b, ZMod (P b).m) ℂ) :
    latticeCellReindex c seq k o V (fun e => f e.val)
      (legPerm (w (seq.symm (sweepCellNode k o))).1 (fun e => f e.val)) =
    V (fun b j => (latticeEdgeWords P c (latticeCellPerm c seq w) f).2 b k
        (cellCheck (Finset.mem_erase.mp j.property).2 o) j)
      (fun b => (latticeEdgeWords P c (latticeCellPerm c seq w) f).1 b k
        (cellCheck (c.mem b) o)) := by
  rw [latticeCellReindex, Matrix.submatrix_apply, latticeCellPerm_word]
  rfl

end
end Q484.Spectral
