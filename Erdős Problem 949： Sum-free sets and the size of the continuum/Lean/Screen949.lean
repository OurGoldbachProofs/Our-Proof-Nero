import DeltaCross
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem screen {I E : M} {family size : M → M} (hf : DefFn1 M family)
    (sub : ∀ j, j ∈ₘ I → family j ⊆ₘ E)
    (eq : ∀ j, j ∈ₘ I → CardEqM (family j) (size j))
    (reg : ∀ j, j ∈ₘ I → IsRegularCardM (size j))
    (unc : ∀ j, j ∈ₘ I → omegaM M ∈ₘ size j)
    (small : ∀ j, j ∈ₘ I → ¬ CardLeM (size j) I)
    {good : M → M → Prop} (hg : Def2 M good)
    (separate : ∀ f : M → M, DefFn1 M f → (∀ j, j ∈ₘ I → f j ∈ₘ family j) →
      ∃ i j, i ∈ₘ I ∧ j ∈ₘ I ∧ i ∈ₘ j ∧ good i (f j)) :
    ∃ i j B, i ∈ₘ I ∧ j ∈ₘ I ∧ i ∈ₘ j ∧ B ⊆ₘ family j ∧
      CardEqM B (size j) ∧ ∀ x, x ∈ₘ B → good i x := by
  classical
  have rel : Def2 M (fun j x => x ∈ₘ family j ∧
      ¬ ∃ i, i ∈ₘ I ∧ i ∈ₘ j ∧ good i x) :=
    (CH.family_mem_def hf).and (Def2.ex_of_def3 ((Def3.of_def1_2 (Def1.mem_const I)).and
      ((Def3.of_def2_02 Def2.mem.swap).and (Def3.of_def2_12 hg.swap)))).not
  by_contra no
  obtain ⟨f,df,hf'⟩ := CH.select_internal I E rel (by
    intro j hj
    by_contra none
    let earlier := fun i x => i ∈ₘ j ∧ x ∈ₘ family j ∧ good i x
    have he : Def2 M earlier := (Def2.of_def1_left (Def1.mem_const j)).and
      ((Def2.of_def1_right (Def1.mem_const (family j))).and hg)
    obtain ⟨i,hi,large⟩ := LargeDelta.large_class (reg j hj) (unc j hj)
      (cardLeM_of_cardEqM (cardEqM_symm (eq j hj))) (small j hj)
      (CH.fiber_def E he) (by
        intro x hx
        have ex : ∃ i, i ∈ₘ I ∧ i ∈ₘ j ∧ good i x := by
          by_contra hn
          exact none ⟨x,sub j hj x hx,hx,hn⟩
        obtain ⟨i,hi,ij,h⟩ := ex
        exact ⟨i,hi,(mem_sepM _).mpr ⟨sub j hj x hx,ij,hx,h⟩⟩)
    let B := sepM E (Def1.of_def2_left i he)
    have spec : ∀ x, x ∈ₘ B → earlier i x := fun _ h => ((mem_sepM _).mp h).2
    have incl : B ⊆ₘ family j := fun x hx => (spec x hx).2.1
    have big := cardLeM_antisymm (cardLeM_trans (cardLeM_of_subM incl)
      (cardLeM_of_cardEqM (eq j hj))) large
    obtain ⟨e,eb⟩ := cardEqM_symm big
    have z := appM_mem eb.1.1 ((reg j hj).1.2 _ mem_omegaM_zero)
    exact no ⟨i,j,B,hi,hj,(spec _ z).1,incl,big,fun x hx => (spec x hx).2.2⟩)
  obtain ⟨i,j,hi,hj,ij,h⟩ := separate f df (fun j hj => (hf' j hj).2.1)
  exact (hf' j hj).2.2 ⟨i,hi,ij,h⟩
#print axioms screen
end E949
