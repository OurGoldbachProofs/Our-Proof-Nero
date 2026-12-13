import PrepMasterDecode
import PrepProduct
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

def StrongMaster (κ : M) (Q : ForcingPoset M) : Prop :=
  let ℙ := prodPoset (poset κ) Q
  ∀ d, d ∈ₘ succCardM (omegaM M) → ∀ R : M → M → Prop, Def2 M R →
  (∀ W X q, W ⊆ₘ X → R X q → R W q) →
  ∀ p, p ∈ₘ ℙ.P → ∃ u X, ple ℙ u p ∧ CardLeM X (omegaM M) ∧
    ∀ q, ple ℙ q u → R X q → ∃ s W t, R W s ∧ ple ℙ t q ∧ ple ℙ t s ∧
      ∀ i, i ∈ₘ vertCode (fstM q) → ¬ i ∈ₘ X →
      ∀ j, j ∈ₘ vertCode (fstM s) → ¬ j ∈ₘ W →
        i ≠ j ∧ edge (edgeCode (fstM t)) i j (succOrdM d)

end E949.Prep.Code
