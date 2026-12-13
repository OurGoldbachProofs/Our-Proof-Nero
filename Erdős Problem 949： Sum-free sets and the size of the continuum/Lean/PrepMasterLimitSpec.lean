import PrepMasterResponse
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.Enc
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- F is a product sequence; b is its matrix cap, with no Q component. -/
structure LimitSpec (κ F b : M) : Prop where
  valid : Valid κ b
  seed : Stronger b (fstM (F ⬝ₘ emptyM M))
  active : topCode b ∈ₘ sideCode b
  coordinates : ∀ x : M, x ∈ₘ fstM (topCode b) ↔
    ∃ i : M, i ∈ₘ omegaM M ∧ x ∈ₘ topSet (F ⬝ₘ i)
  ranks : ∀ r : M, r ∈ₘ sndM (topCode b) ↔
    ∃ i : M, i ∈ₘ omegaM M ∧ r ∈ₘ height (F ⬝ₘ i)
  nodes : ∀ z : M, z ∈ₘ nodeCode b → z ≠ topCode b →
    ∃ i : M, i ∈ₘ omegaM M ∧ z ∈ₘ family (F ⬝ₘ i)
  extendsEach : ∀ i : M, i ∈ₘ omegaM M →
    family (F ⬝ₘ i) ⊆ₘ nodeCode b ∧ topSet (F ⬝ₘ i) ⊆ₘ fstM (topCode b) ∧
    height (F ⬝ₘ i) ∈ₘ sndM (topCode b) ∧
    ∀ y : M, y ∈ₘ nodeCode b → fstM y ⊆ₘ topSet (F ⬝ₘ i) → y ∈ₘ family (F ⬝ₘ i)

end E949.Prep.Code
