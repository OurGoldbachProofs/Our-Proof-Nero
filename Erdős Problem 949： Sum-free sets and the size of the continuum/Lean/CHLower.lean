import CHExponent
import CHReflection
import CHBlockSeq

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder

namespace E949.CHStage
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- The weak separation property used by the cardinal argument. In the
strong unbounded matrix apply the cross-rank bound at the successor of d. -/
def Separates (R : M) (colour : M → M → M → Prop) : Prop :=
  ∀ d : M, d ∈ₘ succCardM (omegaM M) →
  ∀ f : M, IsFuncM f (succCardM (omegaM M)) (powersetM R) →
    (∀ i : M, i ∈ₘ succCardM (omegaM M) →
      (∃ x : M, x ∈ₘ (f ⬝ₘ i)) ∧ IsFiniteM (f ⬝ₘ i)) →
    (∀ i : M, i ∈ₘ succCardM (omegaM M) →
      ∀ j : M, j ∈ₘ succCardM (omegaM M) → i ∈ₘ j →
      ∀ x : M, x ∈ₘ (f ⬝ₘ i) → ¬ x ∈ₘ (f ⬝ₘ j)) →
    ∃ i : M, i ∈ₘ succCardM (omegaM M) ∧
      ∃ j : M, j ∈ₘ succCardM (omegaM M) ∧ i ∈ₘ j ∧
      ∀ x : M, x ∈ₘ (f ⬝ₘ i) → ∀ y : M, y ∈ₘ (f ⬝ₘ j) → ¬ colour x y d

theorem lower {R : M} (card : IsCardinalM R)
    {colour : M → M → M → Prop} (hc : Def3 M colour)
    (total : ∀ x, x ∈ₘ R → ∀ y, y ∈ₘ R → x ≠ y →
      ∃ d, d ∈ₘ succCardM (omegaM M) ∧ colour x y d)
    (sep : Separates R colour) :
    CardLeM R (succCardM (cardM (powersetM (omegaM M)))) := by
  by_contra strict
  have hμ : IsInfCardinalM (cardM (powersetM (omegaM M))) := continuum_inf
  have hs := succCardM_spec hμ.1
  have sub := hs.1.1.1 _ hs.2.2.1
  have hi : IsInfCardinalM (succCardM (cardM (powersetM (omegaM M)))) :=
    ⟨hs.1,subM_trans hμ.2 sub⟩
  have seed : succCardM (cardM (powersetM (omegaM M))) ⊆ₘ R := by
    rcases ord_trichotomy hs.1.1 card.1 with h|h|h
    · exact card.1.1 _ h
    · rw [h]; exact subM_refl _
    · exact (strict (cardLeM_of_subM (hs.1.1.1 _ h))).elim
  have big := subM_trans omega1_sub sub
  obtain ⟨W,β,hw,sw,_,hβ,outside,reflect⟩ :=
    reflection hi (cardLeM_of_subM big) seed strict chi_bound hc
  obtain ⟨d,U,hd,su,large,same⟩ := abundant (β := β) hw hc
    (fun x hx => total x (sw _ hx) β hβ (fun e => outside (e ▸ hx)))
  obtain ⟨f,hf,fn,hits⟩ := block_sequence W β U d hc su large same
    (fun B hb cb => reflect B d hb cb (hw d (big d hd)))
  have whole : IsFuncM f (succCardM (omegaM M)) (powersetM R) := by
    apply codomain_reduce hf
    intro A ha
    obtain ⟨i,hi,rfl⟩ := (range_iff hf).mp ha
    exact mem_powersetM.mpr (subM_trans (mem_powersetM.mp (appM_mem hf hi)) sw)
  obtain ⟨i,hi,j,hj,hij,avoid⟩ := sep d hd f whole fn
    (fun i hi j hj hij => (hits i hi j hj hij).1)
  obtain ⟨x,hx,y,hy,c⟩ := (hits i hi j hj hij).2
  exact avoid x hx y hy c

#print axioms lower
end E949.CHStage
