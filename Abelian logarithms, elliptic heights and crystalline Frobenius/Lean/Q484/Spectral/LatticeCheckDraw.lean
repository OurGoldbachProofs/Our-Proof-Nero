import Q484.Spectral.LatticeCheckStage
import Q484.Spectral.LatticeCellDraw
import Q484.Spectral.LatticeNetwork

namespace Q484.Spectral
noncomputable section
open scoped Classical

variable {r R n : ℕ} {A : Type} {P : A → FixedPorts r R}
    {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
    (w : ∀ i : Fin n, nodeDraw (latticeStop c seq) (fun e => ZMod (P e.1).m) i)
    (a : A) (k : Fin (R^3)) (y : ↥(reachedChecks R (P a).sites))

def latticeCheckPerm (j : ↥((P a).sites.erase (c.star a))) : Equiv.Perm (ZMod (P a).m) :=
  (w (seq.symm (sweepCheckNode k a y))).1 (checkInputPort c seq k a y j)

theorem latticeCheckPerm_word (x : checkCols c seq k a y) :
    checkInputWords c seq k a y (legPerm (w (seq.symm (sweepCheckNode k a y))).1 x) =
      fun j => latticeCheckPerm c seq w a k y j (checkInputWords c seq k a y x j) := by
  funext j
  rfl

def latticeDrawShuffle : PortShuffle (chamberPorts P c) where
  outCell b l z := (latticeCellPerm c seq w b l z).symm
  outCheck _ _ _ := Equiv.refl _
  inCell _ _ _ _ := Equiv.refl _
  inCheck := latticeCheckPerm c seq w

theorem latticeCheckMatrix_draw (f : latticeEdgeAssignment P) :
    latticeCheckMatrix c seq k a y (Equiv.refl _) (fun _ => Equiv.refl _)
        (fun _ _ => false) (fun e => f e.val)
        (legPerm (w (seq.symm (sweepCheckNode k a y))).1 (fun e => f e.val)) =
      portGate ((latticeDrawShuffle c seq w).outCell a k y
        ((latticeEdgeWords P c (latticeCellPerm c seq w) f).1 a k y) +
        (∑ j, (latticeDrawShuffle c seq w).inCheck a k y j
          ((latticeEdgeWords P c (latticeCellPerm c seq w) f).2 a k y j)) = 0) := by
  simp only [latticeCheckMatrix, Matrix.of_apply, latticeCheckPerm_word, Equiv.refl_apply,
    latticeDrawShuffle, latticeEdgeWords_star, Equiv.symm_apply_apply, Bool.false_eq_true,
    ↓reduceIte, portGate]
  rfl

end
end Q484.Spectral
