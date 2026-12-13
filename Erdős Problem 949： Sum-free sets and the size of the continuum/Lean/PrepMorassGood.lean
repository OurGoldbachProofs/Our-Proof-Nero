import PrepMorassParts
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {κ p : M} (h : Valid κ p)
include h

theorem Valid.good : Good (nodes (nodeCode p)) := by
  have core : ∀ X Y : M, ∀ r s : Level M, tagged (nodeCode p) X r.val → tagged (nodeCode p) Y s.val →
      (X ⊆ₘ Y → r ≤ s ∧ (¬ Y ⊆ₘ X → r < s)) ∧
      (s < r → ∃ z, z ∈ₘ nodeCode p ∧ fstM z ⊆ₘ X ∧ ¬ X ⊆ₘ fstM z ∧ (X ∩ₘ Y) ⊆ₘ fstM z) := by
    intro X Y r s hx hy
    have c := (h.2.2.1 _ hx).2 _ hy
    simp only [fstM_opairM,sndM_opairM] at c
    exact c
  constructor
  · rintro ⟨u,r⟩ ⟨X,hx,m⟩
    have b := (h.2.2.1 _ m).1
    rw [sndM_opairM] at b
    exact b
  · rintro ⟨u,r⟩ ⟨X,hx,m⟩ ⟨v,s⟩ ⟨Y,hy,n⟩
    change points X = u at hx
    change points Y = v at hy
    subst u v
    exact fun sub => ((core _ _ _ _ m n).1 sub).1
  · rintro ⟨u,r⟩ ⟨X,hx,m⟩ ⟨v,s⟩ ⟨Y,hy,n⟩
    change points X = u at hx
    change points Y = v at hy
    subst u v
    exact fun sub => ((core _ _ _ _ m n).1 sub.1).2 sub.2
  · rintro ⟨u,r⟩ ⟨X,hx,m⟩ ⟨v,s⟩ ⟨Y,hy,n⟩ lt
    change points X = u at hx
    change points Y = v at hy
    subst u v
    obtain ⟨z,hz,a,b,c⟩ := (core X Y r s m n).2 lt
    obtain ⟨Z,t,_,rfl⟩ := h.node_mem hz
    simp only [fstM_opairM] at a b c
    exact ⟨(points Z,t),(mem_nodes _ _ _).mpr hz,⟨a,b⟩,fun i hi => c i (mem_interM.mpr hi)⟩

theorem Valid.greatest {X : M} {r : Level M} (ht : topCode p = opairM X r.val) :
    TopNode (nodes (nodeCode p)) (points X,r) := by
  constructor
  · exact (mem_nodes _ _ _).mpr (by unfold tagged; rw [← ht]; exact h.2.1.1)
  · rintro y ⟨Y,he,m⟩
    have b := h.2.1.2.1 _ m
    rw [fstM_opairM,ht,fstM_opairM] at b
    rw [← he]
    exact b
#print axioms Valid.good
end E949.Prep.Code

