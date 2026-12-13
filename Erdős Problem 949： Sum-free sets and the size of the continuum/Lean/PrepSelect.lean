import PrepStrong
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
local notation "ω₁" => succCardM (omegaM M)
def Blocks (I : M) (B : M → M) : Prop :=
  (∀ i, i ∈ₘ I → IsFiniteM (B i)) ∧
  ∀ i j, i ∈ₘ I → j ∈ₘ I → i ≠ j → ∀ x, x ∈ₘ (B i) → ¬ x ∈ₘ (B j)

def Late (R : M) (colour : M → M → M → Prop) : Prop :=
  ∀ (lam E I : M) (B d : M → M), IsRegularCardM lam → ω₁ ∈ₘ lam → E ⊆ₘ R → CardEqM E lam →
  CardEqM I ω₁ → DefFn1 M B → DefFn1 M d → (∀ i, i ∈ₘ I → B i ⊆ₘ R) → (∀ i, i ∈ₘ I → d i ∈ₘ ω₁) → Blocks I B →
  ∃ bad : M, CardLeM bad (omegaM M) ∧ ∀ j, j ∈ₘ I → ¬ j ∈ₘ bad →
  ∃ Y : M, Y ⊆ₘ E ∧ CardEqM Y lam ∧ ∀ x, x ∈ₘ Y → ¬ x ∈ₘ (B j) ∧
    ∀ y, y ∈ₘ (B j) → ∃ c, colour x y c ∧ (d j) ⊆ₘ c

def High (I : M) (A ht : M → M) (m : M) : Prop :=
  ∀ i, i ∈ₘ I → (∃ x, x ∈ₘ (A i)) ∧ ∀ x, x ∈ₘ (A i) → m ∈ₘ (ht x)

def Leaf (R : M) (ht : M → M) (colour cover : M → M → M → Prop) : Prop :=
  ∀ r : M, r ⊆ₘ R → IsFiniteM r →
  ∃ m k : M, m ∈ₘ ω₁ ∧ IsRegularCardM k ∧ k ∈ₘ R ∧
    ∀ (I J : M) (A B : M → M) (d : M), CardLeM k I → CardLtM k J →
    DefFn1 M A → DefFn1 M B → (∀ i, i ∈ₘ I → A i ⊆ₘ R) → (∀ j, j ∈ₘ J → B j ⊆ₘ R) →
    Blocks I A → Blocks J B → High I A ht m → High J B ht m →
    (∀ i j, i ∈ₘ I → j ∈ₘ J → ∀ x, x ∈ₘ (A i) → ¬ x ∈ₘ (B j)) →
    d ∈ₘ ω₁ →
    ∃ i j, i ∈ₘ I ∧ j ∈ₘ J ∧
      ∀ x, x ∈ₘ (A i) → ∀ y, y ∈ₘ (B j) →
        (∀ z, z ∈ₘ r → cover x y z) ∧ ∃ c, colour x y c ∧ d ∈ₘ c
end E949.Prep


