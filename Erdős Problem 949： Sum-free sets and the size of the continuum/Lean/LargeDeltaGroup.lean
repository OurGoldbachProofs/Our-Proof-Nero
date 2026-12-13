import LargeDeltaThin
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Constructible Erdos1127.Cohen Erdos1127.Forcing
open scoped FirstOrder

namespace E949.LargeDelta
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- A group of κ indices in R001 §4. Once the root r is known we may
discard a small set of indices, avoid a small set of coordinates on
every petal, and make a root-dependent internal color constant. -/
theorem group {κ I : M} (reg : IsRegularCardM κ) (unc : omegaM M ∈ₘ κ)
    (size : CardEqM I κ) {f : M → M} (hf : DefFn1 M f)
    (fin : ∀ i, i ∈ₘ I → IsFiniteM (f i))
    (discard forbidden palette : M → M) (color : M → M → M)
    (sd : ∀ r, IsFiniteM r → ¬ CardLeM κ (discard r))
    (sf : ∀ r, IsFiniteM r → ¬ CardLeM κ (forbidden r))
    (sp : ∀ r, IsFiniteM r → ¬ CardLeM κ (palette r))
    (hc : ∀ r, IsFiniteM r → DefFn1 M (color r))
    (maps : ∀ r, IsFiniteM r → ∀ i, i ∈ₘ I → r ⊆ₘ f i →
      ¬ i ∈ₘ discard r → (f i ∩ₘ forbidden r) ⊆ₘ r → color r i ∈ₘ palette r) :
    ∃ J r c : M, J ⊆ₘ I ∧ CardEqM J κ ∧ IsFiniteM r ∧ c ∈ₘ palette r ∧
      (∀ i j, i ∈ₘ J → j ∈ₘ J → i ≠ j → (f i ∩ₘ f j) = r) ∧
      ∀ i, i ∈ₘ J → r ⊆ₘ f i ∧ ¬ i ∈ₘ discard r ∧
        (f i ∩ₘ forbidden r) ⊆ₘ r ∧ color r i = c := by
  obtain ⟨A,r,_,subA,szA,fr,_,ds,part⟩ := thin reg unc size hf fin forbidden sf
    (DefFn1.const (emptyM M)) (not_cardLeM_of_ord_lt reg.1.1 unc)
    (fun _ _ => mem_omegaM_zero)
  have szB := delete_small reg unc szA (sd r fr)
  have subB : (A \ₘ discard r) ⊆ₘ A := fun _ h => (mem_sdiffM.mp h).1
  have valid : ∀ i, i ∈ₘ (A \ₘ discard r) → color r i ∈ₘ palette r := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_sdiffM.mp hi
    exact maps r fr i (subA i ha) (part i ha).1 hb (part i ha).2.1
  obtain ⟨J,c,subJ,szJ,cin,same⟩ := homogeneous reg unc szB (hc r fr) (sp r fr) valid
  have ja := subM_trans subJ subB
  refine ⟨J,r,c,subM_trans ja subA,szJ,fr,cin,
    fun i j hi hj => ds i j (ja _ hi) (ja _ hj),?_⟩
  intro i hi
  exact ⟨(part i (ja i hi)).1,(mem_sdiffM.mp (subJ i hi)).2,
    (part i (ja i hi)).2.1,same i hi⟩

#print axioms group
end E949.LargeDelta
