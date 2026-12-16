import Q484.Spectral.LatticeEdges
import Q484.Spectral.SweepFrontier

namespace Q484.Spectral
noncomputable section
open scoped Classical

variable {r R n : ℕ} {A : Type} {P : A → FixedPorts r R} {g : Fin r → ℝ}
    (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
    (k : Fin (R^3)) (a : A) (y : ↥(reachedChecks R (P a).sites))

private theorem cell_ne_check (e : LatticeEdge P) (h : edgeSupplied e) :
    (seq.symm (edgeCellNode e h)).val ≠ (seq.symm (sweepCheckNode k a y)).val := by
  intro eq
  have bad := seq.symm.injective (Fin.ext eq)
  simp [edgeCellNode, sweepCellNode, sweepCheckNode] at bad

def checkInputPort (j : ↥((P a).sites.erase (c.star a))) :
    nodeInputs (latticeStop c seq) (seq.symm (sweepCheckNode k a y)) := by
  refine ⟨⟨a,k,y,⟨j.val,(Finset.mem_erase.mp j.property).2⟩⟩, ?_⟩
  simp [latticeStop, (Finset.mem_erase.mp j.property).1, edgeCheckNode]

def checkOutputPort :
    nodeOutputs (latticeStart c seq) (seq.symm (sweepCheckNode k a y)) := by
  refine ⟨⟨a,k,y,⟨c.star a,c.mem a⟩⟩, ?_⟩
  simp [latticeStart, edgeCheckNode]

theorem checkInputPort_surjective : Function.Surjective (checkInputPort c seq k a y) := by
  rintro ⟨e,h⟩
  unfold latticeStop at h
  split at h
  · split at h
    · rename_i he
      exact (cell_ne_check seq k a y e he (Nat.succ.inj h)).elim
    · omega
  · rename_i hj
    have hn := seq.symm.injective (Fin.ext (Nat.succ.inj h))
    rcases e with ⟨b,l,z,j⟩
    change sweepCheckNode (P := P) l b z = sweepCheckNode k a y at hn
    cases hn
    exact ⟨⟨j.val, Finset.mem_erase.mpr ⟨hj,j.property⟩⟩, rfl⟩

theorem checkOutputPort_unique
    (e : nodeOutputs (latticeStart c seq) (seq.symm (sweepCheckNode k a y))) :
    checkOutputPort c seq k a y = e := by
  rcases e with ⟨e,h⟩
  unfold latticeStart at h
  split at h
  · rename_i hj
    have hn := seq.symm.injective (Fin.ext (Nat.succ.inj h))
    rcases e with ⟨b,l,z,j⟩
    change sweepCheckNode (P := P) l b z = sweepCheckNode k a y at hn
    cases hn
    have eq : j = ⟨c.star a,c.mem a⟩ := Subtype.ext hj
    subst j
    rfl
  · split at h
    · rename_i he
      exact (cell_ne_check seq k a y e he (Nat.succ.inj h)).elim
    · omega

def checkInputPorts := Equiv.ofBijective (checkInputPort c seq k a y)
  ⟨fun _ _ h => Subtype.ext (congrArg (fun e => e.val.2.2.2.val) h),
    checkInputPort_surjective c seq k a y⟩

def checkOutputPorts : Unit ≃
    nodeOutputs (latticeStart c seq) (seq.symm (sweepCheckNode k a y)) where
  toFun _ := checkOutputPort c seq k a y
  invFun _ := ()
  left_inv _ := rfl
  right_inv := checkOutputPort_unique c seq k a y

def checkInputWords :
    ((e : nodeInputs (latticeStop c seq) (seq.symm (sweepCheckNode k a y))) →
      ZMod (P e.val.1).m) ≃ (↥((P a).sites.erase (c.star a)) → ZMod (P a).m) :=
  (Equiv.piCongrLeft (fun e => ZMod (P e.val.1).m) (checkInputPorts c seq k a y)).symm

def checkOutputWords :
    ((e : nodeOutputs (latticeStart c seq) (seq.symm (sweepCheckNode k a y))) →
      ZMod (P e.val.1).m) ≃ ZMod (P a).m :=
  (Equiv.piCongrLeft (fun e => ZMod (P e.val.1).m) (checkOutputPorts c seq k a y)).symm.trans
    (Equiv.funUnique Unit (ZMod (P a).m))

end
end Q484.Spectral
