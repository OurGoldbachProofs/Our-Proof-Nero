import PrepMasterLimitSpec
import PrepMasterEncode
import PrepMorassRealize
import PrepMorassRepresent
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

variable {κ p q : M} {a b : Approx M (Level M)}

theorem step_nodes (hp : Represents κ p a) (hq : Represents κ q b)
    (sub : nodeCode p ⊆ₘ nodeCode q)
    (back : ∀ y : M, y ∈ₘ nodeCode q → fstM y ⊆ₘ fstM (topCode p) → y ∈ₘ nodeCode p) :
    EndExtension a.nodes b.nodes := by
  constructor
  · rw [← hp.nodesEq,← hq.nodesEq]
    exact nodes_sub sub
  intro y hy x hx hyx
  have s := hyx.trans (a.greatest.2 _ hx)
  rw [← hq.nodesEq] at hy
  obtain ⟨Y,e,tag⟩ := hy
  rw [← hp.nodesEq]
  refine ⟨Y,e,back _ tag ?_⟩
  rw [fstM_opairM]
  apply points_sub.mp
  rwa [e,hp.coords]

theorem lift_nodes (vp : Valid κ p) (vq : Valid κ q)
    (hp : Represents κ p a) (hq : Represents κ q b) (e : EndExtension a.nodes b.nodes) :
    nodeCode p ⊆ₘ nodeCode q ∧ fstM (topCode p) ⊆ₘ fstM (topCode q) ∧
    ∀ y : M, y ∈ₘ nodeCode q → fstM y ⊆ₘ fstM (topCode p) → y ∈ₘ nodeCode p := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨X,r,_,rfl⟩ := vp.node_mem hz
    exact (hq.node_iff X r).mpr (e.1 ((hp.node_iff X r).mp hz))
  · apply points_sub.mp
    rw [hp.coords,hq.coords]
    exact b.greatest.2 _ (e.1 a.greatest.1)
  · intro z hz hsub
    obtain ⟨X,r,_,rfl⟩ := vq.node_mem hz
    rw [fstM_opairM] at hsub
    apply (hp.node_iff X r).mpr
    apply e.2 _ ((hq.node_iff X r).mp hz) _ a.greatest.1
    change points X ⊆ a.top.1
    rw [← hp.coords]
    exact points_sub.mpr hsub

theorem node_unique (vp : Valid κ p) (hp : Represents κ p a)
    {n : M} (bd : Bounded κ n) (eq : nodes n = a.nodes) : nodeCode p = n := by
  apply extM
  intro z
  constructor
  · intro hz
    obtain ⟨X,r,_,rfl⟩ := vp.node_mem hz
    exact (mem_nodes n X r).mp (eq.symm ▸ (hp.node_iff X r).mp hz)
  · intro hz
    obtain ⟨X,r,_,rfl⟩ := bd.unpack hz
    exact (hp.node_iff X r).mpr (eq ▸ (mem_nodes n X r).mpr hz)

theorem step_strict (hp : Represents κ p a) (hq : Represents κ q b)
    (sub : fstM (topCode p) ⊆ₘ fstM (topCode q))
    (ne : ¬ fstM (topCode q) ⊆ₘ fstM (topCode p)) : a.top.1 ⊂ b.top.1 := by
  rw [← hp.coords,← hq.coords]
  exact ⟨points_sub.mpr sub,fun h => ne (points_sub.mp h)⟩

#print axioms node_unique
end E949.Prep.Code
