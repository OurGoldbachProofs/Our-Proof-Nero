import CHField
import CHBlocking
import CHClosureFamily

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal Erdos949Regular
open scoped FirstOrder
namespace E949.CH
variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]

/-- Close under translated midpoint defects. Each translated fiber is itself
a good set, so this argument does not require counting an external image. -/
theorem feasible_mid (F : CompleteOrderedFieldM N) (S : N)
    (free : SumFree (carrier F S)) (hg : SmallGood F S) :
    Feasible F.R (fun W => ∀ U : Submodule ℚ (ElemM F),
      (U : Set (ElemM F)) = carrier F W →
        ∀ a ∈ U, Ez (carrier F S) a ⊆ U) := by
  let P : N → N → Prop := fun z x => ∃ l a : ElemM F,
    l.val = z ∧ a.val = x ∧ a ∈ (fun b : ElemM F => b + (1/2 : ℚ) • l) ''
      (Ez (carrier F S) l)
  have hP : Def2 N P := CHDef.midpoint F S
  refine ⟨fun x _ z => P x z,Def3.of_def2_02 hP,?_,?_⟩
  · intro x hx _ _
    let l : ElemM F := ⟨x,hx⟩
    let B := sepM F.R (Def1.of_def2_left x hP)
    have mem : ∀ z : N, z ∈ₘ B ↔ z ∈ₘ F.R ∧ P x z :=
      fun _ => mem_sepM (Def1.of_def2_left x hP)
    have repr : ∀ a ∈ carrier F B,
        ∃ b ∈ Ez (carrier F S) l, b + (1/2 : ℚ) • l = a := by
      intro a ha
      obtain ⟨u,v,hu,hv,b,hb,he⟩ := ((mem a.val).mp ha).2
      have e : u = l := ElemM.ext hu
      have e' : v = a := ElemM.ext hv
      subst u
      subst v
      exact ⟨b,hb,he⟩
    refine ⟨B,hg B (fun z hz => ((mem z).mp hz).1) ?_ ?_,
      fun z hz hp => (mem z).mpr ⟨hz,hp⟩⟩
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := repr a ha
      exact hb.2.2
    · intro a ha c hc
      obtain ⟨b,hb,rfl⟩ := repr a ha
      obtain ⟨d,hd,rfl⟩ := repr c hc
      rw [show b + (1/2 : ℚ) • l + (d + (1/2 : ℚ) • l) = b + (d+l) by module]
      exact free b hb.1 (d+l) hd.2.1
  · intro W _ _ closed U hu a ha b hb
    have haW : a.val ∈ₘ W := (show a ∈ carrier F W by rw [← hu]; exact ha)
    have hm : b + (1/2 : ℚ) • a ∈ U := by
      change b + (1/2 : ℚ) • a ∈ (U : Set (ElemM F))
      rw [hu]
      exact closed a.val haW a.val haW _ (b + (1/2 : ℚ) • a).mem
        ⟨a,_,rfl,rfl,b,hb,rfl⟩
    simpa using U.sub_mem hm (U.smul_mem (1/2 : ℚ) ha)

#print axioms feasible_mid
end E949.CH
