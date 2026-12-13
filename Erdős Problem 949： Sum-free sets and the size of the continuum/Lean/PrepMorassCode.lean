import PrepMorassMatrix
import Erdos1127.Forcing.Cardinals
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

noncomputable def pack (nodes top verts side edges : M) :=
  opairM nodes (opairM top (opairM verts (opairM side edges)))

theorem pack_eq {n t v s e n' t' v' s' e' : M} :
    pack n t v s e = pack n' t' v' s' e' ↔ n = n' ∧ t = t' ∧ v = v' ∧ s = s' ∧ e = e' := by
  constructor
  · intro h
    obtain ⟨hn,h⟩ := opairM_inj h
    obtain ⟨ht,h⟩ := opairM_inj h
    obtain ⟨hv,h⟩ := opairM_inj h
    exact ⟨hn,ht,hv,opairM_inj h⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    rfl

def points (x : M) : Set M := {i | i ∈ₘ x}
theorem points_sub {x y : M} : points x ⊆ points y ↔ x ⊆ₘ y := Iff.rfl
theorem points_inj : Function.Injective (points (M := M)) := by
  intro x y h
  exact subM_antisymm (points_sub.mp h.subset) (points_sub.mp h.symm.subset)

theorem points_union (x y : M) : points (x ∪ₘ y) = points x ∪ points y :=
  Set.ext fun _ => mem_unionM

def edge (e i j c : M) := opairM (opairM i j) c ∈ₘ e
def tagged (n X r : M) := opairM X r ∈ₘ n

theorem tagged_insert (n X r Y t : M) :
    tagged (insertM (opairM X r) n) Y t ↔ (Y = X ∧ t = r) ∨ tagged n Y t := by
  unfold tagged
  rw [mem_insertM]
  exact or_congr ⟨opairM_inj, by rintro ⟨rfl,rfl⟩; rfl⟩ Iff.rfl

theorem edge_union (e f i j c : M) :
    edge (e ∪ₘ f) i j c ↔ edge e i j c ∨ edge f i j c := mem_unionM

noncomputable def nodeCode (p : M) := fstM p
noncomputable def topCode (p : M) := fstM (sndM p)
noncomputable def vertCode (p : M) := fstM (sndM (sndM p))
noncomputable def sideCode (p : M) := fstM (sndM (sndM (sndM p)))
noncomputable def edgeCode (p : M) := sndM (sndM (sndM (sndM p)))

@[simp] theorem pack_node (n t v s e : M) : nodeCode (pack n t v s e) = n := by
  simp [nodeCode,pack,fstM_opairM]
@[simp] theorem pack_top (n t v s e : M) : topCode (pack n t v s e) = t := by
  simp [topCode,pack,fstM_opairM,sndM_opairM]
@[simp] theorem pack_vert (n t v s e : M) : vertCode (pack n t v s e) = v := by
  simp [vertCode,pack,fstM_opairM,sndM_opairM]
@[simp] theorem pack_side (n t v s e : M) : sideCode (pack n t v s e) = s := by
  simp [sideCode,pack,fstM_opairM,sndM_opairM]
@[simp] theorem pack_edge (n t v s e : M) : edgeCode (pack n t v s e) = e := by
  simp [edgeCode,pack,sndM_opairM]

theorem defNode : DefFn1 M nodeCode := defFn1_fstM
theorem defTop : DefFn1 M topCode := by
  have h := DefFn1.comp (defFn1_sndM (M := M)) defFn1_fstM
  exact h
theorem defVert : DefFn1 M vertCode := by
  have h := DefFn1.comp (defFn1_sndM (M := M)) defTop
  exact h
theorem defSide : DefFn1 M sideCode := by
  have h := DefFn1.comp (defFn1_sndM (M := M)) defVert
  exact h
theorem defEdge : DefFn1 M edgeCode := by
  have h := DefFn1.comp (defFn1_sndM (M := M)) (DefFn1.comp defFn1_sndM (DefFn1.comp defFn1_sndM defFn1_sndM))
  exact h

#print axioms pack_eq
#print axioms defEdge
end E949.Prep.Code
