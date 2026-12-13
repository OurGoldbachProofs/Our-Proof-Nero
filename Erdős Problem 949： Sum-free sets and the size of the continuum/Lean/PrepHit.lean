import PrepSelect
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
def Hit (K k θ : M) (f : M → M → M) : Prop :=
  ∀ (I J : M) (A B d : M → M), CardLeM k I → CardLtM k J →
  DefFn1 M A → DefFn1 M B → DefFn1 M d →
  (∀ i, i ∈ₘ I → A i ⊆ₘ K) → (∀ j, j ∈ₘ J → B j ⊆ₘ K) →
  (∀ i, i ∈ₘ I → d i ∈ₘ θ) → Blocks I A → Blocks J B →
    ∃ i j, i ∈ₘ I ∧ j ∈ₘ J ∧ ∀ x, x ∈ₘ A i → ∀ y, y ∈ₘ B j → x ≠ y ∧ f x y = d i
end E949.Prep
