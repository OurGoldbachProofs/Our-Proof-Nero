import Erdos1127.Forcing.Cardinals
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Prep

def Level (M : Type) [L_ZFC.Structure M] [M ⊨ ZFC] :=
  {x : M // x ∈ₘ succCardM (omegaM M)}

namespace Level
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

def val (x : Level M) : M := x.1
theorem property (x : Level M) : x.val ∈ₘ succCardM (omegaM M) := x.2
theorem ord (x : Level M) : IsOrdinalM x.val :=
  isOrdinalM_mem (succCardM_spec omegaM_isCardinal).1.1 x.property

noncomputable instance : LinearOrder (Level M) where
  le x y := x.val ⊆ₘ y.val
  lt x y := x.val ∈ₘ y.val
  le_refl _ _ h := h
  le_trans _ _ _ a b z h := b z (a z h)
  le_antisymm _ _ a b := Subtype.ext (extM fun z => ⟨a z,b z⟩)
  le_total x y := by
    change x.val ⊆ₘ y.val ∨ y.val ⊆ₘ x.val
    rw [ord_sub_iff x.ord y.ord,ord_sub_iff y.ord x.ord]
    rcases ord_trichotomy x.ord y.ord with h|h|h <;> tauto
  lt_iff_le_not_ge x y := by
    change x.val ∈ₘ y.val ↔ x.val ⊆ₘ y.val ∧ ¬ y.val ⊆ₘ x.val
    rw [ord_sub_iff x.ord y.ord]
    constructor
    · intro h
      exact ⟨Or.inl h,fun rev => y.ord.2.1 _ h (rev _ h)⟩
    · rintro ⟨h|h,hn⟩
      · exact h
      · exact (hn (fun _ a => h.symm ▸ a)).elim
  toDecidableLE := Classical.decRel _
  toDecidableEq := Classical.typeDecidableEq _
  toDecidableLT := Classical.decRel _

noncomputable instance : OrderBot (Level M) where
  bot := ⟨emptyM M,ord_mem_trans (succCardM_spec omegaM_isCardinal).1.1
    mem_omegaM_zero (succCardM_spec omegaM_isCardinal).2.2.1⟩
  bot_le _ := fun z hz => (notMem_emptyM z hz).elim

theorem lt_iff (x y : Level M) : x < y ↔ x.val ∈ₘ y.val := Iff.rfl
theorem le_iff (x y : Level M) : x ≤ y ↔ x.val ⊆ₘ y.val := Iff.rfl
end Level
end E949.Prep
