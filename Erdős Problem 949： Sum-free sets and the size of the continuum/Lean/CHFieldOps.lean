import CHSubmodule
import CHClosureFamily
import CHField
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder

namespace E949.CH
variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]

theorem feasible_binary (F : CompleteOrderedFieldM N)
    (op : ElemM F → ElemM F → ElemM F)
    (hd : Def3 N (fun x y z => ∃ a b : ElemM F,
      a.val = x ∧ b.val = y ∧ (op a b).val = z)) :
    Feasible F.R (fun W => ∀ x ∈ carrier F W, ∀ y ∈ carrier F W, op x y ∈ carrier F W) := by
  refine ⟨_,hd,?_,?_⟩
  · intro x hx y hy
    let a : ElemM F := ⟨x,hx⟩
    let b : ElemM F := ⟨y,hy⟩
    refine ⟨_,countable_singleton (op a b).val,?_⟩
    rintro z _ ⟨s,t,hs,ht,rfl⟩
    have es : s = a := ElemM.ext hs
    have et : t = b := ElemM.ext ht
    rw [es,et]
    exact mem_pairM.mpr (Or.inl rfl)
  · intro W _ _ closed a ha b hb
    exact closed _ ha _ hb _ (op a b).mem ⟨a,b,rfl,rfl,rfl⟩

theorem feasible_inv (F : CompleteOrderedFieldM N) :
    Feasible F.R (fun W => ∀ x ∈ carrier F W, x⁻¹ ∈ carrier F W) := by
  refine ⟨_,Def3.of_def2_02 (CHDef.invGraph F),?_,?_⟩
  · intro x hx y hy
    let a : ElemM F := ⟨x,hx⟩
    refine ⟨_,countable_singleton (a⁻¹).val,?_⟩
    rintro z _ ⟨s,hs,rfl⟩
    rw [show s = a from ElemM.ext hs]
    exact mem_pairM.mpr (Or.inl rfl)
  · intro W _ _ closed a ha
    exact closed _ ha _ ha _ (a⁻¹).mem ⟨a,rfl,rfl⟩

/-- A definable family of singleton operations suffices for rational closure. -/
theorem feasible_field (F : CompleteOrderedFieldM N) :
    Feasible F.R (fun W => ∃ U : Submodule ℚ (ElemM F), (U : Set (ElemM F)) = carrier F W) := by
  have h₀ := Feasible.const F.R F.zero F.zero_mem
  have h₁ := Feasible.const F.R F.one F.one_mem
  have ha := feasible_binary F (· + ·) (CHDef.addGraph F)
  have hm := feasible_binary F (· * ·) (CHDef.mulGraph F)
  have hs := feasible_binary F (· - ·) (CHDef.subGraph F)
  apply (h₀.and (h₁.and (ha.and (hm.and (hs.and (feasible_inv F)))))).mono
  rintro W ⟨zero,one,add,mul,sub,inv⟩
  refine submodule_of_closed F _ zero one add mul ?_ (fun x hx _ => inv x hx)
  intro x hx
  simpa only [zero_sub] using sub 0 zero x hx

#print axioms feasible_field
end E949.CH
