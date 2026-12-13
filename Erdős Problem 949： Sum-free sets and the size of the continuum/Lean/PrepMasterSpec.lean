import PrepMasterLimitSpec
import StrongMaster
import PrepMasterSucc
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

def GeneralMaster (κ : M) (Q : ForcingPoset M) : Prop :=
  let ℙ := prodPoset (poset κ) Q
  ∀ c : Level M, ∀ R : M → M → M → Prop, Def3 M R →
  (∀ n W X q, W ⊆ₘ X → R n X q → R n W q) →
  ∀ p, p ∈ₘ ℙ.P → ∃ u D X, u ∈ₘ ℙ.P ∧ ple ℙ u p ∧
    D ⊆ₘ ℙ.P ∧ CardLeM D (omegaM M) ∧ (∀ s, s ∈ₘ D → ple Q (sndM u) (sndM s)) ∧ CardLeM X (omegaM M) ∧
    ∀ q, ple ℙ q u → ∀ n, n ∈ₘ omegaM M → R n X q →
    ∃ s W t, s ∈ₘ D ∧ R n W s ∧ ple ℙ t q ∧ ple ℙ t s ∧
      ∀ i, i ∈ₘ vertCode (fstM q) → ¬ i ∈ₘ X →
      ∀ j, j ∈ₘ vertCode (fstM s) → ¬ j ∈ₘ W →
        i ≠ j ∧ edge (edgeCode (fstM t)) i j (Order.succ c).val
end E949.Prep.Code
