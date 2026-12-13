import Erdos1127.Forcing.Cardinals
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
def Strong (R : M) (colour : M → M → M → Prop) : Prop :=
  ∀ d : M, d ∈ₘ succCardM (omegaM M) →
  ∀ f : M, IsFuncM f (succCardM (omegaM M)) (powersetM R) →
    (∀ i : M, i ∈ₘ succCardM (omegaM M) →
      (∃ x : M, x ∈ₘ (f ⬝ₘ i)) ∧ IsFiniteM (f ⬝ₘ i)) →
    (∀ i : M, i ∈ₘ succCardM (omegaM M) →
      ∀ j : M, j ∈ₘ succCardM (omegaM M) → i ∈ₘ j →
      ∀ x : M, x ∈ₘ (f ⬝ₘ i) → ¬ x ∈ₘ (f ⬝ₘ j)) →
    ∃ i : M, i ∈ₘ succCardM (omegaM M) ∧
      ∃ j : M, j ∈ₘ succCardM (omegaM M) ∧ i ∈ₘ j ∧
      ∀ x : M, x ∈ₘ (f ⬝ₘ i) → ∀ y : M, y ∈ₘ (f ⬝ₘ j) → ∃ c : M, c ∈ₘ succCardM (omegaM M) ∧ colour x y c ∧ d ∈ₘ c
end E949.Prep
