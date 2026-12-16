import Q484.Spectral.LatticeCellStage
import Q484.Spectral.LatticeCheckStage
import Q484.Spectral.SweepNodeCounts

namespace Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive

private def onOrder {I J : Type} (seq : I ≃ J) (V : I → Type)
    (f : ∀ j, V (seq.symm j)) (i : I) : V i :=
  Eq.mp (congrArg V (seq.symm_apply_apply i)) (f (seq i))

private theorem onOrder_symm {I J : Type} (seq : I ≃ J) (V : I → Type)
    (f : ∀ j, V (seq.symm j)) (j : J) : onOrder seq V f (seq.symm j) = f j := by
  unfold onOrder
  have aux (x : J) (hx : x = j) (eq : seq.symm x = seq.symm j) :
      Eq.mp (congrArg V eq) (f x) = f j := by
    subst x
    rfl
  exact aux _ (seq.apply_symm_apply j) (seq.symm_apply_apply _)

variable {r R n : ℕ} {A : Type} [Fintype A] {P : A → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)

abbrev latticeVertexShape (i : Fin n) :=
  Matrix ((e : nodeOutputs (latticeStart c seq) i) → ZMod (P e.val.1).m)
    ((e : nodeInputs (latticeStop c seq) i) → ZMod (P e.val.1).m) ℂ

def latticeVertex (V : Matrix (cellRows c) (∀ a, ZMod (P a).m) ℂ) :
    ∀ i : Fin n, latticeVertexShape c seq i :=
  onOrder seq (latticeVertexShape c seq) fun z => by
    rcases z with ⟨k, o | ⟨a,y⟩⟩
    · exact latticeCellReindex c seq k o V
    · exact latticeCheckMatrix c seq k a y (Equiv.refl _) (fun _ => Equiv.refl _)
        (fun _ _ => false)

theorem latticeVertex_cell (V : Matrix (cellRows c) (∀ a, ZMod (P a).m) ℂ)
    (k : Fin (R^3)) (o : Fin r → Fin R) :
    latticeVertex c seq V (seq.symm (sweepCellNode k o)) =
      latticeCellReindex c seq k o V := by
  unfold latticeVertex
  rw [onOrder_symm]
  rfl

theorem latticeVertex_check (V : Matrix (cellRows c) (∀ a, ZMod (P a).m) ℂ)
    (k : Fin (R^3)) (a : A) (y : ↥(reachedChecks R (P a).sites)) :
    latticeVertex c seq V (seq.symm (sweepCheckNode k a y)) =
      latticeCheckMatrix c seq k a y (Equiv.refl _) (fun _ => Equiv.refl _)
        (fun _ _ => false) := by
  unfold latticeVertex
  rw [onOrder_symm]
  rfl

theorem latticeVertex_signed (i : Fin n) :
    signedSweepColumns (latticeVertex c seq (latticeCellMatrix c) i) := by
  obtain ⟨⟨k,o | ⟨a,y⟩⟩,rfl⟩ := seq.symm.surjective i
  · rw [show (k, Sum.inl o) = (sweepCellNode (P := P) k o) from rfl, latticeVertex_cell]
    exact latticeCellNode_signed c seq k o
  · rw [show (k, Sum.inr ⟨a,y⟩) = (sweepCheckNode (P := P) k a y) from rfl, latticeVertex_check]
    exact latticeCheckMatrix_signed c seq k a y _ _ _

end
end Q484.Spectral


