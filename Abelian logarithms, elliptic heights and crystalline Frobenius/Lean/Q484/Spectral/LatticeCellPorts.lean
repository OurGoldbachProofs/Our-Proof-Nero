import Q484.Spectral.LatticeEdges
import Q484.Spectral.LatticeCellProduct
import Q484.Spectral.SweepFrontier

namespace Q484.Spectral
noncomputable section
open scoped Classical

variable {r R n : ℕ} {A : Type} {P : A → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
  (k : Fin (R^3)) (o : Fin r → Fin R)

private theorem atCell (u : SweepNode P)
    (h : (seq.symm u).val + 1 = (seq.symm (sweepCellNode k o)).val + 1) :
    u = sweepCellNode k o :=
  seq.symm.injective (Fin.ext (Nat.succ.inj h))

private theorem cellInfo (e : LatticeEdge P) (he : edgeSupplied e)
    (h : edgeCellNode e he = sweepCellNode k o) :
    e.2.1 = k ∧ e.2.2.1.val = checkAt e.2.2.2.val o := by
  have hp : e.2.1 = k ∧ Classical.choose he = o := by
    simpa only [edgeCellNode, sweepCellNode, Prod.mk.injEq, Sum.inl.injEq] using h
  exact ⟨hp.1, (Classical.choose_spec he).trans (congrArg (checkAt e.2.2.2.val) hp.2)⟩

theorem latticeCellInput_info
    (e : nodeInputs (latticeStop c seq) (seq.symm (sweepCellNode k o))) :
    e.val.2.2.2.val = c.star e.val.1 ∧ e.val.2.1 = k ∧
      e.val.2.2.1.val = checkAt e.val.2.2.2.val o := by
  have h := e.property
  unfold latticeStop at h
  split at h
  · rename_i hj
    split at h
    · rename_i he
      exact ⟨hj, cellInfo k o e.val he (atCell seq k o _ h)⟩
    · have := (seq.symm (sweepCellNode k o)).isLt
      omega
  · have he := atCell seq k o _ h
    simp [edgeCheckNode, sweepCheckNode, sweepCellNode] at he

theorem latticeCellOutput_info
    (e : nodeOutputs (latticeStart c seq) (seq.symm (sweepCellNode k o))) :
    e.val.2.2.2.val ≠ c.star e.val.1 ∧ e.val.2.1 = k ∧
      e.val.2.2.1.val = checkAt e.val.2.2.2.val o := by
  have h := e.property
  unfold latticeStart at h
  split at h
  · have he := atCell seq k o _ h
    simp [edgeCheckNode, sweepCheckNode, sweepCellNode] at he
  · rename_i hj
    split at h
    · rename_i he
      exact ⟨hj, cellInfo k o e.val he (atCell seq k o _ h)⟩
    · omega

def latticeCellInputEdge (a : A) :
    nodeInputs (latticeStop c seq) (seq.symm (sweepCellNode k o)) := by
  let e : LatticeEdge P := ⟨a,k,cellCheck (c.mem a) o,⟨c.star a,c.mem a⟩⟩
  have h : edgeSupplied e := ⟨o,rfl⟩
  refine ⟨e, ?_⟩
  unfold latticeStop
  rw [if_pos (show e.2.2.2.val = c.star e.1 from rfl), dif_pos h,
    edgeCellNode_eq e h o rfl] <;> rfl

def latticeCellOutputEdge (a : A) (j : ↥((P a).sites.erase (c.star a))) :
    nodeOutputs (latticeStart c seq) (seq.symm (sweepCellNode k o)) := by
  have hj := Finset.mem_erase.mp j.property
  let e : LatticeEdge P := ⟨a,k,cellCheck hj.2 o,⟨j.val,hj.2⟩⟩
  have h : edgeSupplied e := ⟨o,rfl⟩
  refine ⟨e, ?_⟩
  unfold latticeStart
  rw [if_neg (show e.2.2.2.val ≠ c.star e.1 from hj.1), dif_pos h,
    edgeCellNode_eq e h o rfl] <;> rfl

def latticeCellInputWords :
    (∀ a, ZMod (P a).m) ≃
      ((e : nodeInputs (latticeStop c seq) (seq.symm (sweepCellNode k o))) →
        ZMod (P e.val.1).m) where
  toFun x e := x e.val.1
  invFun x a := x (latticeCellInputEdge c seq k o a)
  left_inv _ := rfl
  right_inv x := by
    funext e
    obtain ⟨hj,hk,hy⟩ := latticeCellInput_info c seq k o e
    rcases e with ⟨⟨a,b,⟨y,_⟩,⟨j,_⟩⟩,_⟩
    change j = c.star a at hj
    change b = k at hk
    change y = checkAt j o at hy
    subst b
    subst y
    subst j
    rfl

def latticeCellOutputWords :
    (∀ a, ↥((P a).sites.erase (c.star a)) → ZMod (P a).m) ≃
      ((e : nodeOutputs (latticeStart c seq) (seq.symm (sweepCellNode k o))) →
        ZMod (P e.val.1).m) where
  toFun x e := x e.val.1 ⟨e.val.2.2.2.val, Finset.mem_erase.mpr
    ⟨(latticeCellOutput_info c seq k o e).1,e.val.2.2.2.property⟩⟩
  invFun x a j := x (latticeCellOutputEdge c seq k o a j)
  left_inv _ := rfl
  right_inv x := by
    funext e
    obtain ⟨_,hk,hy⟩ := latticeCellOutput_info c seq k o e
    rcases e with ⟨⟨a,b,⟨y,_⟩,⟨j,_⟩⟩,_⟩
    change b = k at hk
    change y = checkAt j o at hy
    subst b
    subst y
    rfl

end
end Q484.Spectral
