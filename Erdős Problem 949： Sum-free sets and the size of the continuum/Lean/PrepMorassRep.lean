import PrepMorassDecode
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

structure Represents (κ p : M) (a : Approx M (Level M)) : Prop where
  normal : p = pack (nodeCode p) (topCode p) (vertCode p) (sideCode p) (edgeCode p)
  top : focused p (fstM (topCode p)) a.top.2
  coords : points (fstM (topCode p)) = a.top.1
  universeBound : fstM (topCode p) ⊆ₘ κ
  smallNodes : CardLeM (nodeCode p) (omegaM M)
  smallTop : CardLeM (fstM (topCode p)) (omegaM M)
  nodesEq : nodes (nodeCode p) = a.nodes
  vertices : points (vertCode p) = a.mat.verts
  sides : nodes (sideCode p) = a.mat.side
  edgeEq : ∀ i ∈ a.mat.verts, ∀ j ∈ a.mat.verts, i ≠ j →
    ∀ c : Level M, coloured p i j c ↔ a.mat.col i j = c

variable {κ p : M} {a : Approx M (Level M)}
theorem Represents.vertex_iff (h : Represents κ p a) (i : M) :
    vertex p i ↔ i ∈ a.mat.verts := by rw [← h.vertices]; rfl
theorem Represents.node_iff (h : Represents κ p a) (X : M) (r : Level M) :
    tagged (nodeCode p) X r.val ↔ (points X,r) ∈ a.nodes := by
  rw [← h.nodesEq,mem_nodes]
theorem Represents.side_iff (h : Represents κ p a) (X : M) (r : Level M) :
    tagged (sideCode p) X r.val ↔ (points X,r) ∈ a.mat.side := by
  rw [← h.sides,mem_nodes]
theorem Represents.rank (h : Represents κ p a) :
    sndM (topCode p) = a.top.2.val := by
  rw [show topCode p = _ from h.top,sndM_opairM]
theorem Represents.node_bound (h : Represents κ p a) {X : M} {r : Level M}
    (hx : tagged (nodeCode p) X r.val) :
    X ⊆ₘ fstM (topCode p) ∧ r ≤ a.top.2 := by
  have hn := (h.node_iff X r).mp hx
  have hs := a.greatest.2 _ hn
  refine ⟨points_sub.mp ?_,a.good.mono _ hn _ a.greatest.1 hs⟩
  rw [h.coords]; exact hs

#print axioms Represents.node_bound
end E949.Prep.Code
