import CHClosureFamily
import CHGreedy
import CHSelect
import CHCardinal
import CHDef
import CHRatio

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder
namespace E949.CH

variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]

def SmallGood (F : CompleteOrderedFieldM N) (S : N) : Prop :=
  ∀ X : N, X ⊆ₘ F.R → (∀ x ∈ carrier F X, x ∉ carrier F S) →
    (∀ x ∈ carrier F X, ∀ y ∈ carrier F X, x+y ∉ carrier F S) →
    CardLeM X (omegaM N)

/-- Close W under an internally chosen family of countable maximal
independent sets. Each external candidate must then conflict with a
selected point already in W. -/
theorem feasible_block (F : CompleteOrderedFieldM N) (S : N) (hg : SmallGood F S)
    (C : ElemM F → Set (ElemM F))
    (hC : Def2 N (fun l x => ∃ a b : ElemM F, a.val = l ∧ b.val = x ∧ b ∈ C a))
    (good : ∀ a, ∀ b ∈ C a, b ∉ carrier F S ∧ b+b ∉ carrier F S) :
    Feasible F.R (fun W => ∀ U : Submodule ℚ (ElemM F),
      (U : Set (ElemM F)) = carrier F W → ∀ a ∈ U, CHRatio.Blocks (carrier F S) U (C a)) := by
  let candidate := fun l x : N => ∃ a b : ElemM F, a.val = l ∧ b.val = x ∧ b ∈ C a
  let conflict := fun x y : N => CHDef.add F x y ∈ₘ S
  have hD : Def2 N conflict := CHDef.pull2 (CHDef.defAdd F) (Def1.mem_const S)
  have sub : ∀ l, l ∈ₘ F.R → ∀ x, candidate l x → x ∈ₘ F.R := by
    rintro l _ x ⟨a,b,_,rfl,_⟩
    exact b.mem
  have sym : ∀ l, l ∈ₘ F.R → ∀ x, candidate l x → ∀ y, candidate l y →
      conflict x y → conflict y x := by
    rintro l _ x ⟨a,b,_,rfl,_⟩ y ⟨c,d,_,rfl,_⟩ h
    change b+d ∈ carrier F S at h
    change d+b ∈ carrier F S
    rwa [add_comm]
  have loop : ∀ l, l ∈ₘ F.R → ∀ x, candidate l x → ¬ conflict x x := by
    rintro l _ x ⟨a,b,_,rfl,hb⟩
    exact (good a b hb).2
  obtain ⟨A,_,defA,spec⟩ := greedy_select F.R hC hD sub sym loop
  refine ⟨fun l _ x => x ∈ₘ A l,Def3.of_def2_02 defA,?_,?_⟩
  · intro l hl _ _
    obtain ⟨hs,ha,hi,_⟩ := spec l hl
    refine ⟨A l,hg (A l) hs ?_ ?_,fun _ _ hx => hx⟩
    · intro x hx
      obtain ⟨a,b,_,e,hb⟩ := ha x.val hx
      have he : b = x := ElemM.ext e
      subst b
      exact (good a x hb).1
    · intro x hx y hy
      exact hi x.val hx y.val hy
  · intro W _ _ closed U hu a ha x hx hxW
    have aw : a.val ∈ₘ W := by
      change a ∈ (U : Set (ElemM F)) at ha
      rwa [hu] at ha
    have excluded : ¬ x.val ∈ₘ A a.val := by
      intro h
      apply hxW
      change x ∈ (U : Set (ElemM F))
      rw [hu]
      exact closed a.val aw a.val aw x.val x.mem h
    obtain ⟨_,ca,_,maximal⟩ := spec a.val a.mem
    obtain ⟨y,hy,edge⟩ := maximal x.val ⟨a,x,rfl,rfl,hx⟩ excluded
    obtain ⟨b,c,hb,rfl,hc⟩ := ca y hy
    have he : b = a := ElemM.ext hb
    subst b
    refine ⟨c,hc,?_,edge⟩
    change c ∈ (U : Set (ElemM F))
    rw [hu]
    exact closed a.val aw a.val aw c.val c.mem hy

#print axioms feasible_block
end E949.CH
