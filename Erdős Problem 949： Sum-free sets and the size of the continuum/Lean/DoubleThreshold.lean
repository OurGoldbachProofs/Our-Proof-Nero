import CHStage

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder

namespace E949.Double
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem threshold_bound {κ : M} {b : M → M}
    (tail : ∀ χ, χ ∈ₘ κ → ∃ m, m ∈ₘ succCardM (omegaM M) ∧
      ∀ i, i ∈ₘ succCardM (omegaM M) → m ∈ₘ i → χ ⊆ₘ b i)
    {t χ : M} (ht : t ∈ₘ succCardM (omegaM M)) (hc : χ ∈ₘ κ) :
    ∃ d, d ∈ₘ succCardM (omegaM M) ∧ ∀ i, i ∈ₘ succCardM (omegaM M) →
      d ∈ₘ i → t ∈ₘ i ∧ χ ⊆ₘ b i := by
  obtain ⟨m,hm,hb⟩ := tail χ hc
  have ho := (succCardM_spec (M := M) omegaM_isCardinal).1.1
  rcases ord_trichotomy (isOrdinalM_mem ho ht) (isOrdinalM_mem ho hm) with lt|eq|gt
  · exact ⟨m,hm,fun i hi h => ⟨(isOrdinalM_mem ho hi).1 m h t lt,hb i hi h⟩⟩
  · subst m
    exact ⟨t,ht,fun i hi h => ⟨h,hb i hi h⟩⟩
  · exact ⟨t,ht,fun i hi h => ⟨h,hb i hi ((isOrdinalM_mem ho hi).1 t h m gt)⟩⟩

#print axioms threshold_bound
end E949.Double
