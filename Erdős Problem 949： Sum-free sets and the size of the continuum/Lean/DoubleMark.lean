import DoubleInput
import EncDef
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model E949.Enc
open scoped FirstOrder
namespace E949.Double
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- Least ordinal in the support of the vector outside the proposed root.
Vector codes omit every zero coordinate. -/
noncomputable def mark (r x : M) : M :=
  ordMinM (fun A a => a ∈ₘ A) Def2.mem.swap (domM x \ₘ r)

theorem defMark : DefFn2 M (mark (M := M)) :=
  fn₂ (((defFn1_sndM.comp defFn1_domM).comp2 defFn1_fstM defFn2_sdiffM).comp
    (defFn1_ordMinM Def2.mem.swap))

theorem mark_min {r x j : M} (hj : IsOrdinalM j) (hjr : ¬ j ∈ₘ r)
    (entry : ∃ q, opairM j q ∈ₘ x) :
    IsOrdinalM (mark r x) ∧ mark r x ∈ₘ (domM x \ₘ r) ∧
    ∀ i, i ∈ₘ mark r x → ¬ i ∈ₘ (domM x \ₘ r) :=
  ordMinM_spec (R := fun A a => a ∈ₘ A) Def2.mem.swap
    ⟨j,hj,mem_sdiffM.mpr ⟨mem_domM.mpr entry,hjr⟩⟩

theorem markSpec {κ E Q : M} {branch : M → M} (card : IsCardinalM κ)
    (bounded : ∀ x, x ∈ₘ E → branch x ⊆ₘ κ)
    (graph : ∀ x, x ∈ₘ E → x ∈ₘ finSubM (branch x ×ₘ Q)) :
    ∀ r x, x ∈ₘ E → r ⊆ₘ branch x →
      (∃ j q, j ∈ₘ branch x ∧ ¬ j ∈ₘ r ∧ q ∈ₘ Q ∧ opairM j q ∈ₘ x) →
      mark r x ∈ₘ (branch x \ₘ r) ∧ ∃ q, opairM (mark r x) q ∈ₘ x := by
  rintro r x hx _ ⟨j,q,hj,hjr,_,entry⟩
  have ord := isOrdinalM_mem card.1 (bounded x hx j hj)
  obtain ⟨hd,hn⟩ := mem_sdiffM.mp (mark_min ord hjr ⟨q,entry⟩).2.1
  obtain ⟨a,ha⟩ := mem_domM.mp hd
  have hp := opairM_mem_prodM.mp ((mem_finSubM.mp (graph x hx)).1 _ ha)
  exact ⟨mem_sdiffM.mpr ⟨hp.1,hn⟩,a,ha⟩

#print axioms defMark
#print axioms markSpec
end E949.Double
