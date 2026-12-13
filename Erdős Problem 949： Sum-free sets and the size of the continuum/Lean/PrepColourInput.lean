import PrepOutput
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
local notation "ω₁" => succCardM (omegaM M)
def LeafHit (R : M) (ht delta roots : M → M) : Prop :=
  ∀ r : M, r ⊆ₘ R → IsFiniteM r →
  ∃ m k : M, m ∈ₘ ω₁ ∧ IsRegularCardM k ∧ k ∈ₘ R ∧
    ∀ (I J : M) (A B : M → M) (d : M), CardLeM k I → CardLtM k J →
    DefFn1 M A → DefFn1 M B → (∀ i, i ∈ₘ I → A i ⊆ₘ R) → (∀ j, j ∈ₘ J → B j ⊆ₘ R) →
    Blocks I A → Blocks J B → High I A ht m → High J B ht m →
    (∀ i j, i ∈ₘ I → j ∈ₘ J → ∀ x, x ∈ₘ (A i) → ¬ x ∈ₘ (B j)) →
    d ∈ₘ ω₁ →
    ∃ i j, i ∈ₘ I ∧ j ∈ₘ J ∧
      ∀ x, x ∈ₘ (A i) → ∀ y, y ∈ₘ (B j) →
        r ⊆ₘ roots (opairM m (opairM x y)) ∧ d ∈ₘ delta (opairM m (opairM x y))
end E949.Prep



