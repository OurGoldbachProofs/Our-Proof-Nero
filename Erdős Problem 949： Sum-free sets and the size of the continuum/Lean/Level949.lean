import Finite949
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949
structure Level (M : Type*) [L_ZFC.Structure M] [M ⊨ ZFC] where
  val : M
  mem : val ∈ₘ succCardM (omegaM M)
namespace Level
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem ordinal (a : Level M) : IsOrdinalM a.val :=
  isOrdinalM_mem (succCardM_spec omegaM_isCardinal).1.1 a.mem
@[ext] theorem ext {a b : Level M} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr
open scoped Classical in
noncomputable instance : LinearOrder (Level M) where
  le a b := a.val ⊆ₘ b.val
  lt a b := a.val ∈ₘ b.val
  le_refl a := subM_refl _
  le_trans _ _ _ := subM_trans
  le_antisymm _ _ h k := ext (subM_antisymm h k)
  le_total a b := by
    rcases ord_trichotomy a.ordinal b.ordinal with h|h|h
    · exact Or.inl (b.ordinal.1 _ h)
    · exact Or.inl (by rw [h]; exact subM_refl _)
    · exact Or.inr (a.ordinal.1 _ h)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      exact ⟨b.ordinal.1 _ h,fun k => mem_irreflM _ (k _ h)⟩
    · rintro ⟨_,n⟩
      rcases ord_trichotomy a.ordinal b.ordinal with h|h|h
      · exact h
      · exact (n (by rw [h]; exact subM_refl _)).elim
      · exact (n (a.ordinal.1 _ h)).elim
  toDecidableLE := fun _ _ => Classical.propDecidable _
noncomputable instance : OrderBot (Level M) where
  bot := ⟨emptyM M,(succCardM_spec omegaM_isCardinal).1.1.1 _
    (succCardM_spec omegaM_isCardinal).2.2.1 _ mem_omegaM_zero⟩
  bot_le a := emptyM_sub a.val

theorem range (x : M) : x ∈ₘ succCardM (omegaM M) ↔ ∃ a : Level M, a.val = x := by
  exact ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,by rintro ⟨a,rfl⟩; exact a.mem⟩

theorem le_iff (a b : Level M) : a ≤ b ↔ a.val ⊆ₘ b.val := Iff.rfl
theorem lt_iff (a b : Level M) : a < b ↔ a.val ∈ₘ b.val := Iff.rfl
theorem bot_val : (⊥ : Level M).val = emptyM M := rfl
#print axioms lt_iff
end Level
end E949
