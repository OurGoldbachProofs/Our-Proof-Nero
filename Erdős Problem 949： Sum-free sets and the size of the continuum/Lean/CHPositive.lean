import CHBlocking
import CHFieldOps
import CHMidClosure
import Reduction949

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal Erdos949Regular
open scoped FirstOrder

namespace E949.CH
open CHRatio
variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]

private theorem fixed_candidate (F : CompleteOrderedFieldM N) (S : N)
    (hg : SmallGood F S) (C : Set (ElemM F))
    (hc : Def1 N (fun x => ∃ a : ElemM F, a.val = x ∧ a ∈ C))
    (good : ∀ x ∈ C, x ∉ carrier F S ∧ x+x ∉ carrier F S) :
    Feasible F.R (fun W => ∀ U : Submodule ℚ (ElemM F),
      (U : Set (ElemM F)) = carrier F W → Blocks (carrier F S) U C) := by
  have hC : Def2 N (fun l x => ∃ a b : ElemM F, a.val=l ∧ b.val=x ∧ b ∈ C) := by
    apply ((Def2.of_def1_left (Def1.mem_const F.R)).and (Def2.of_def1_right hc)).iff_of_equiv
    intro l x
    constructor
    · rintro ⟨hl,b,hb,h⟩
      exact ⟨⟨l,hl⟩,b,rfl,hb,h⟩
    · rintro ⟨a,b,rfl,rfl,h⟩
      exact ⟨a.mem,b,rfl,h⟩
  exact (feasible_block F S hg (fun _ => C) hC (fun _ => good)).mono
    (fun W h U he => h U he 0 U.zero_mem)

private theorem finite_scales (R : N) (T : ℚ → N → Prop)
    (h : ∀ q, Feasible R (T q)) :
    Feasible R (fun W => ∀ q, scale q → T q W) := by
  apply ((h 2).and ((h 3).and (h 5))).mono
  rintro W ⟨h2,h3,h5⟩ q (rfl|rfl|rfl)
  · exact h2
  · exact h3
  · exact h5

private theorem finite_ratios (R : N) (T : ℚ → N → Prop)
    (h : ∀ q, Feasible R (T q)) :
    Feasible R (fun W => ∀ q, ratio q → T q W) := by
  apply ((h (1/32)).and ((finite_scales R T h).and
    ((h (1/4)).and ((h (1/2)).and ((h (3/4)).and (h (5/4))))))).mono
  rintro W ⟨h32,hi,h14,h12,h34,h54⟩ q (rfl|hq|rfl|rfl|rfl|rfl)
  · exact h32
  · exact hi q hq
  · exact h14
  · exact h12
  · exact h34
  · exact h54

/-- All closures are taken in the model. Only the final finite system
of algebraic incompatibilities is evaluated in the ambient field. -/
theorem internal_CH (ch : N ⊨ CH_sentence) (F : CompleteOrderedFieldM N) :
    questionM F.R F.add := by
  apply (inside F).mpr
  intro S _ free
  by_contra no
  have hg : SmallGood F S := fun _ => good_countable F ch S no
  have cand := fixed_candidate F S hg
    {x | x ∉ carrier F S ∧ x+x ∉ carrier F S} (CHDef.candidates F S) (fun _ h => h)
  have ratios := finite_ratios F.R (fun r W => ∀ U : Submodule ℚ (ElemM F),
      (U : Set (ElemM F)) = carrier F W →
        ∀ l ∈ U, Blocks (carrier F S) U (Brl (carrier F S) r l))
    (fun r => feasible_block F S hg (Brl (carrier F S) r) (CHDef.brl F S r)
      (fun _ _ h => ⟨h.1,h.2.1⟩))
  have scales := finite_scales F.R (fun q W => ∀ U : Submodule ℚ (ElemM F),
      (U : Set (ElemM F)) = carrier F W → Blocks (carrier F S) U (test (carrier F S) q))
    (fun q => fixed_candidate F S hg (test (carrier F S) q) (CHDef.test F S q) (by
      rintro _ ⟨f,hf,rfl⟩
      refine ⟨hf.2.1,?_⟩
      rw [← add_smul,← two_mul]
      exact hf.2.2))
  have meet : Feasible F.R (fun W => (carrier F S).Nonempty →
      ∃ s ∈ carrier F S, s ∈ carrier F W) := by
    by_cases h : (carrier F S).Nonempty
    · obtain ⟨s,hs⟩ := h
      exact (Feasible.const F.R s.val s.mem).mono (fun _ hm _ => ⟨s,hs,hm⟩)
    · exact (feasible_field F).mono (fun _ _ hs => (h hs).elim)
  have all := (feasible_field F).and (meet.and
    ((feasible_mid F S free hg).and (cand.and (ratios.and scales))))
  obtain ⟨W,_,small,⟨U,he⟩,hm,hexc,hc,hb,ht⟩ := all.obtain (0 : ElemM F).val (0 : ElemM F).mem
  have proper : U ≠ ⊤ := by
    obtain ⟨a,ha⟩ := outside_countable F small
    intro ht
    apply ha
    rw [← he,ht]
    exact Submodule.mem_top
  exact impossible (carrier F S) free U proper
    (by
      intro hs
      obtain ⟨s,hs,hW⟩ := hm hs
      exact ⟨s,hs,show s ∈ (U : Set (ElemM F)) by rw [he]; exact hW⟩)
    (hexc U he) (hc U he) (fun r hr => hb r hr U he) (fun q hq => ht q hq U he)

theorem positive (con : Consistent ZFC) : Consistent (insert sentence949 ZFC) :=
  positive_of_internal_CH (fun _ _ _ h F => internal_CH h F) con

#print axioms internal_CH
#print axioms positive
end E949.CH
