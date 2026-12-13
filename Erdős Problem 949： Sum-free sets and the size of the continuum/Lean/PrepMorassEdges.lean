import PrepMorassGood
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]


variable (a : Approx M (Level M)) (e : M)
def ExactEdges : Prop :=
  ∀ z : M, z ∈ₘ e ↔ ∃ i ∈ a.mat.verts, ∃ j ∈ a.mat.verts,
    i ≠ j ∧ z = opairM (opairM i j) (a.mat.col i j).val

theorem exact_edges : ∃ e, ExactEdges a e := by
  let pairs := {z : M × M | z.1 ∈ a.mat.verts ∧ z.2 ∈ a.mat.verts ∧ z.1 ≠ z.2}
  have fin : pairs.Finite := (a.mat.finiteV.prod a.mat.finiteV).subset
    (fun _ h => ⟨h.1,h.2.1⟩)
  obtain ⟨E,_,he⟩ := finite_realize (fin.image (fun z => opairM (opairM z.1 z.2) (a.mat.col z.1 z.2).val))
  refine ⟨E,fun z => ?_⟩
  change z ∈ members E ↔ _
  rw [he]
  constructor
  · rintro ⟨⟨i,j⟩,⟨hi,hj,ne⟩,rfl⟩
    exact ⟨i,hi,j,hj,ne,rfl⟩
  · rintro ⟨i,hi,j,hj,ne,rfl⟩
    exact ⟨(i,j),⟨hi,hj,ne⟩,rfl⟩

variable {a e}
theorem ExactEdges.iff {i j c : M} (h : ExactEdges a e) :
    edge e i j c ↔ i ∈ a.mat.verts ∧ j ∈ a.mat.verts ∧ i ≠ j ∧ c = (a.mat.col i j).val := by
  unfold edge
  rw [h]
  constructor
  · rintro ⟨u,hu,v,hv,ne,eq⟩
    obtain ⟨e1,e2⟩ := opairM_inj eq
    obtain ⟨rfl,rfl⟩ := opairM_inj e1
    exact ⟨hu,hv,ne,e2⟩
  · rintro ⟨hi,hj,ne,rfl⟩
    exact ⟨_,hi,_,hj,ne,rfl⟩

theorem ExactEdges.dom (h : ExactEdges a e) (i j : M) :
    opairM i j ∈ₘ domM e ↔ i ∈ a.mat.verts ∧ j ∈ a.mat.verts ∧ i ≠ j := by
  rw [mem_domM]
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨hi,hj,ne,_⟩ := h.iff.mp hc
    exact ⟨hi,hj,ne⟩
  · rintro ⟨hi,hj,ne⟩
    exact ⟨_,h.iff.mpr ⟨hi,hj,ne,rfl⟩⟩

theorem ExactEdges.func (h : ExactEdges a e) :
    IsFuncM e (domM e) (succCardM (omegaM M)) := by
  constructor
  · intro z hz
    obtain ⟨i,hi,j,hj,ne,rfl⟩ := (h z).mp hz
    exact opairM_mem_prodM.mpr ⟨(h.dom i j).mpr ⟨hi,hj,ne⟩,(a.mat.col i j).property⟩
  · intro x hx
    obtain ⟨c,hc⟩ := mem_domM.mp hx
    obtain ⟨i,hi,j,hj,ne,eq⟩ := (h _).mp hc
    obtain ⟨rfl,rfl⟩ := opairM_inj eq
    refine ⟨_, (a.mat.col i j).property,hc,?_⟩
    intro d hd
    exact (h.iff.mp hd).2.2.2
#print axioms ExactEdges.func
end E949.Prep.Code
