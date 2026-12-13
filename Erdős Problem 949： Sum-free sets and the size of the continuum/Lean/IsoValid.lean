import Internal949
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder
namespace E949.Iso
variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]

/-- A partial additive graph. The empty initial segment is allowed. -/
def Valid (U zero : N) (add : N → N → N) (Q : N → N → Prop) (K : N) : Prop :=
  K ⊆ₘ U ∧ (zero ∈ₘ K ∨ K = emptyM N) ∧
    (∀ x, x ∈ₘ K → ∀ y, y ∈ₘ K → add x y ∈ₘ K) ∧
    (∀ x, x ∈ₘ K → ∀ y, y ∈ₘ U → Q x y → y ∈ₘ K) ∧
    (∀ x, x ∈ₘ K → ∀ y, y ∈ₘ K → (fstM x = fstM y ∨ sndM x = sndM y) → x = y)

end E949.Iso
