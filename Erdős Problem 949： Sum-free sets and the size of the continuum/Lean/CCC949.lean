import LargeDeltaGroup
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem cc_from_thinning (ℙ : ForcingPoset M) {κ : M} (reg : IsRegularCardM κ)
    (unc : omegaM M ∈ₘ κ) {supp : M → M} (hs : DefFn1 M supp)
    (R : M) (bounded : ∀ p, p ∈ₘ ℙ.P → supp p ⊆ₘ R)
    (fin : ∀ p, p ∈ₘ ℙ.P → IsFiniteM (supp p))
    (forbidden palette : M → M) (color : M → M → M)
    (sf : ∀ r, IsFiniteM r → ¬ CardLeM κ (forbidden r))
    (sp : ∀ r, IsFiniteM r → ¬ CardLeM κ (palette r))
    (hc : ∀ r, IsFiniteM r → DefFn1 M (color r))
    (maps : ∀ r, IsFiniteM r → ∀ p, p ∈ₘ ℙ.P → r ⊆ₘ supp p →
      (supp p ∩ₘ forbidden r) ⊆ₘ r → color r p ∈ₘ palette r)
    (cross : M → M → M → Prop)
    (strong : ∀ r, IsFiniteM r → ∀ J, CardEqM J κ → ∀ f : M → M, DefFn1 M f →
      (∀ i, i ∈ₘ J → f i ⊆ₘ R) →
      (∀ i, i ∈ₘ J → IsFiniteM (f i)) →
      (∀ i j, i ∈ₘ J → j ∈ₘ J → i ≠ j → (f i ∩ₘ f j) = r) →
      ∃ i j, i ∈ₘ J ∧ j ∈ₘ J ∧ i ≠ j ∧ cross r (f i) (f j))
    (merge : ∀ p q, p ∈ₘ ℙ.P → q ∈ₘ ℙ.P → ∀ r, (supp p ∩ₘ supp q) = r →
      (supp p ∩ₘ forbidden r) ⊆ₘ r → (supp q ∩ₘ forbidden r) ⊆ₘ r →
      color r p = color r q → cross r (supp p) (supp q) → Forcing.compat ℙ p q) :
    IsKappaCCM ℙ κ := by
  refine ⟨reg.1,?_⟩
  intro A anti
  by_cases h : CardLeM κ A
  · obtain ⟨e,he⟩ := h
    have functionDef := DefFn2.fix_left defFn2_appM e
    have mem : ∀ i, i ∈ₘ κ → (e ⬝ₘ i) ∈ₘ ℙ.P :=
      fun i hi => anti.1 _ (appM_mem he.1 hi)
    have zero : ∀ r : M, IsFiniteM r → ¬ CardLeM κ (emptyM M) :=
      fun _ _ => fun ⟨f,hf⟩ => notMem_emptyM _ (appM_mem hf.1 (reg.1.2 _ mem_omegaM_zero))
    obtain ⟨J,r,c,sub,eq,fr,_,ds,good⟩ := LargeDelta.group reg unc
      (cardM_eq_iff.mp (show cardM κ = cardM κ from rfl)) (functionDef.comp hs)
      (fun i hi => fin _ (mem i hi)) (fun _ => emptyM M) forbidden palette
      (fun r i => color r (e ⬝ₘ i)) zero sf sp (fun r hr => functionDef.comp (hc r hr))
      (fun r hr i hi sub _ avoid => maps r hr _ (mem i hi) sub avoid)
    obtain ⟨i,j,hi,hj,ne,edge⟩ := strong r fr J eq _ (functionDef.comp hs)
      (fun i hi => bounded _ (mem i (sub i hi))) (fun i hi => fin _ (mem i (sub i hi))) ds
    have a := sub i hi
    have b := sub j hj
    exact (anti.2 _ _ (appM_mem he.1 a) (appM_mem he.1 b) (fun e => ne (he.2 i a j b e))
      (merge _ _ (mem i a) (mem j b) r (ds i j hi hj ne)
        (good i hi).2.2.1 (good j hj).2.2.1
        ((good i hi).2.2.2.trans (good j hj).2.2.2.symm) edge)).elim
  · apply cardM_lt_iff.mp
    rw [cardM_eq_self reg.1.1]
    exact (LargeDelta.small_iff reg.1.1 A).mp h
#print axioms cc_from_thinning
end E949
