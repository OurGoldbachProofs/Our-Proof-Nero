import Semantics949
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder
namespace E949
variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]

def carrier (F : CompleteOrderedFieldM N) (A : N) : Set (ElemM F) :=
  {x | x.val ∈ₘ A}

theorem avoids_iff (F : CompleteOrderedFieldM N) {A S : N}
    (ha : ∀ x : N, x ∈ₘ A → x ∈ₘ F.R) :
    avoidsM F.add A S ↔
      ∀ x ∈ carrier F A, ∀ y ∈ carrier F A, x+y ∉ carrier F S := by
  constructor
  · intro h x hx y hy hz
    exact h x.val hx y.val hy (x+y).val hz
      (opairM_appM_mem F.add_fn (opairM_mem_prodM.mpr ⟨x.mem,y.mem⟩))
  · intro h x hx y hy z hz he
    apply h ⟨x,ha x hx⟩ hx ⟨y,ha y hy⟩ hy
    change (F.add ⬝ₘ opairM x y) ∈ₘ S
    rwa [appM_eq_of_mem F.add_fn he]

theorem inside (F : CompleteOrderedFieldM N) :
    questionM F.R F.add ↔
      ∀ S : N, (∀ x : N, x ∈ₘ S → x ∈ₘ F.R) →
      (∀ x ∈ carrier F S, ∀ y ∈ carrier F S, x+y ∉ carrier F S) →
      ∃ A : N, (∀ x : N, x ∈ₘ A → x ∈ₘ F.R) ∧ CardEqM A F.R ∧
        (∀ x ∈ carrier F A, x ∉ carrier F S) ∧
        ∀ x ∈ carrier F A, ∀ y ∈ carrier F A, x+y ∉ carrier F S := by
  constructor
  · intro h S hs hf
    obtain ⟨A,⟨⟨ha,hc⟩,hd⟩,hh⟩ := h S ⟨hs,(avoids_iff F hs).mpr hf⟩
    exact ⟨A,ha,hc,fun x hx => hd x.val hx,(avoids_iff F ha).mp hh⟩
  · rintro h S ⟨hs,hf⟩
    obtain ⟨A,ha,hc,hd,hh⟩ := h S hs ((avoids_iff F hs).mp hf)
    exact ⟨A,⟨⟨ha,hc⟩,fun x hx => hd ⟨x,ha x hx⟩ hx⟩,(avoids_iff F ha).mpr hh⟩

#print axioms inside
end E949
