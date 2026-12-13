import CHRequests

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder

namespace E949.Double
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {height : M → M}

noncomputable def maximum (branch : M → M) (hh : DefFn1 M height) (x : M) : M :=
  sUnionM (imageM (branch x) hh)

theorem maximum_eq (branch : M → M) (hh : DefFn1 M height) (x : M) :
    maximum branch hh x = sUnionM (imageM (branch x) hh) := rfl

theorem defMax {branch : M → M} (hb : DefFn1 M branch) (hh : DefFn1 M height) :
    DefFn1 M (maximum branch hh) :=
  (hb.comp (CHStage.image_def hh)).comp defFn1_sUnionM

theorem maxOrd (branch : M → M) (hh : DefFn1 M height) {E : M}
    (fin : ∀ x, x ∈ₘ E → IsFiniteM (branch x))
    (bound : ∀ x, x ∈ₘ E → ∀ a, a ∈ₘ branch x → height a ∈ₘ succCardM (omegaM M)) :
    ∀ x, x ∈ₘ E → maximum branch hh x ∈ₘ succCardM (omegaM M) := by
  intro x hx
  have ho := (succCardM_spec (M := M) omegaM_isCardinal).1.1
  have sub : imageM (branch x) hh ⊆ₘ succCardM (omegaM M) := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := (mem_imageM hh).mp hz
    exact bound x hx a ha
  have hord : IsOrdinalM (maximum branch hh x) :=
    isOrdinalM_sUnion (fun z hz => isOrdinalM_mem ho (sub z hz))
  have small : CardLeM (branch x) (omegaM M) :=
    cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _)))
      (cardLeM_of_subM (omegaM_isOrdinal.1 _ (isFiniteM_iff_cardM_mem_omegaM.mp (fin x hx))))
  obtain ⟨α,hα,hsub⟩ := CHStage.bounded ⟨omegaM_isCardinal,subM_refl _⟩ sub
    (CHStage.image_bound hh small)
  have ha := isOrdinalM_mem ho hα
  have hle : maximum branch hh x ⊆ₘ α := by
    intro z hz
    obtain ⟨t,ht,hzt⟩ := mem_sUnionM.mp hz
    exact ha.1 t (hsub t ht) z hzt
  rcases (ord_sub_iff hord ha).mp hle with h|h
  · exact ho.1 α hα _ h
  · exact h.symm ▸ hα

theorem maxLe (branch : M → M) (hh : DefFn1 M height) {E : M} :
    ∀ x, x ∈ₘ E → ∀ a, a ∈ₘ branch x → height a ⊆ₘ maximum branch hh x :=
  fun _ _ a ha _ hz => mem_sUnionM.mpr ⟨height a,(mem_imageM hh).mpr ⟨a,ha,rfl⟩,hz⟩

#print axioms defMax
#print axioms maxOrd
#print axioms maxLe
end E949.Double
