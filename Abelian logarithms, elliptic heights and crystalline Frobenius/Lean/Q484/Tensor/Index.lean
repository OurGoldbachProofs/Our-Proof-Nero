import Mathlib

/-! Full selections, Q484 lines 476 and 684–691.
Here S is the label subgroup, W the reduction of the saturated lattice.
The equivalence in the coordinate statements is supplied by the choice
of a lattice basis extended to the ambient lattice (lines 569–571).
H parametrizes the other registers, of dimension H₀ in line 472. -/

namespace Q484.Tensor

section
variable {G : Type*} [AddCommGroup G] (S W : AddSubgroup G)

theorem intersection_relIndex :
    (S ⊓ W).relIndex W = S.relIndex (S ⊔ W) := by
  rw [AddSubgroup.inf_relIndex_right, AddSubgroup.relIndex_sup_left]

theorem intersection_index_mul :
    (S ⊓ W).relIndex W * (S ⊔ W).index = S.index := by
  rw [intersection_relIndex]
  exact AddSubgroup.relIndex_mul_index le_sup_left

theorem intersection_index_div [Finite G] :
    (S ⊓ W).relIndex W = S.index / (S ⊔ W).index := by
  have hpos := Nat.pos_of_ne_zero (S ⊔ W).index_ne_zero_of_finite
  rw [← intersection_index_mul S W, Nat.mul_div_cancel _ hpos]

theorem subgroup_card_relIndex {A B : AddSubgroup G} (h : A ≤ B) :
    Nat.card A * A.relIndex B = Nat.card B := by
  simpa only [AddSubgroup.relIndex_bot_left] using
    AddSubgroup.relIndex_mul_relIndex ⊥ A B bot_le h

theorem intersection_frequencies :
    S.index * Nat.card ↥(S ⊓ W) = (S ⊔ W).index * Nat.card W := by
  rw [← intersection_index_mul S W, ← subgroup_card_relIndex
    (show S ⊓ W ≤ W from inf_le_right)]
  ring

theorem coset_frequency_count :
    (S ⊓ W).relIndex S * ((S ⊔ W).index * Nat.card W) = Nat.card G := by
  rw [← intersection_frequencies]
  calc
    _ = S.index * (Nat.card ↥(S ⊓ W) * (S ⊓ W).relIndex S) := by ring
    _ = _ := by rw [subgroup_card_relIndex inf_le_left, S.index_mul_card]

end

section
variable {N b w : ℕ} [NeZero N]
  (S W : AddSubgroup (Fin b → ZMod N))

theorem grid_card (N b : ℕ) [NeZero N] :
    Nat.card (Fin b → ZMod N) = N ^ b := by
  rw [Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card,
    Nat.card_eq_fintype_card, Fintype.card_fin]

theorem full_label_count : S.index * Nat.card S = N ^ b :=
  S.index_mul_card.trans (grid_card N b)

theorem character_column_count (e : W ≃ (Fin w → ZMod N)) :
    S.index * Nat.card ↥(S ⊓ W) = (S ⊔ W).index * N ^ w := by
  rw [intersection_frequencies, Nat.card_congr e, grid_card]

theorem unpadded_register_count (e : W ≃ (Fin w → ZMod N)) :
    (S ⊓ W).relIndex S * ((S ⊔ W).index * N ^ w) = N ^ b := by
  rw [← grid_card N w, ← Nat.card_congr e, coset_frequency_count, grid_card]

theorem original_state_card (H : Type*) (L k : ℕ) :
    Nat.card (H × ((Fin k → Fin L) → Fin S.index × S)) =
      Nat.card H * N ^ (b * L ^ k) := by
  rw [Nat.card_prod, Nat.card_fun, Nat.card_prod, Nat.card_fun]
  simp only [Nat.card_fin]
  rw [full_label_count, pow_mul]

theorem original_state_finrank (H : Type*) [Finite H] (L k : ℕ) :
    Module.finrank ℂ ((H × ((Fin k → Fin L) → Fin S.index × S)) → ℂ) =
      Nat.card H * N ^ (b * L ^ k) := by
  classical
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite S
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_eq_nat_card,
    original_state_card]

theorem unpadded_state_card (e : W ≃ (Fin w → ZMod N)) (H : Type*) (L k : ℕ) :
    Nat.card (H × ((Fin k → Fin L) →
      (S ⧸ ((S ⊓ W).comap S.subtype)) × Fin (S ⊔ W).index × (Fin w → ZMod N))) =
      Nat.card H * N ^ (b * L ^ k) := by
  have hq : Nat.card (S ⧸ ((S ⊓ W).comap S.subtype)) = (S ⊓ W).relIndex S := rfl
  rw [Nat.card_prod, Nat.card_fun, Nat.card_prod, Nat.card_prod, hq,
    grid_card, Nat.card_fun]
  simp only [Nat.card_fin]
  rw [unpadded_register_count S W e, pow_mul]

theorem unpadded_state_finrank (e : W ≃ (Fin w → ZMod N))
    (H : Type*) [Finite H] (L k : ℕ) :
    Module.finrank ℂ ((H × ((Fin k → Fin L) →
      (S ⧸ ((S ⊓ W).comap S.subtype)) × Fin (S ⊔ W).index × (Fin w → ZMod N))) → ℂ) =
      Nat.card H * N ^ (b * L ^ k) := by
  classical
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite (S ⧸ ((S ⊓ W).comap S.subtype))
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_eq_nat_card,
    unpadded_state_card S W e]

variable (f : (Fin w → ZMod N) →+ (Fin b → ZMod N))
  (r : (Fin b → ZMod N) →+ (Fin w → ZMod N))

noncomputable def split_grid_equiv (hr : Function.LeftInverse r f) :
    f.range ≃ (Fin w → ZMod N) :=
  (Equiv.ofInjective f hr.injective).symm

theorem split_character_column_count (hr : Function.LeftInverse r f) :
    S.index * Nat.card ↥(S ⊓ f.range) = (S ⊔ f.range).index * N ^ w :=
  character_column_count S f.range (split_grid_equiv f r hr)

theorem split_unpadded_state_finrank (hr : Function.LeftInverse r f)
    (H : Type*) [Finite H] (L k : ℕ) :
    Module.finrank ℂ ((H × ((Fin k → Fin L) →
      (S ⧸ ((S ⊓ f.range).comap S.subtype)) × Fin (S ⊔ f.range).index ×
        (Fin w → ZMod N))) → ℂ) =
      Nat.card H * N ^ (b * L ^ k) :=
  unpadded_state_finrank S f.range (split_grid_equiv f r hr) H L k

open Matrix

/-- Reduction of an integral column map modulo N. -/
def reducedColumnMap (N : ℕ) (A : Matrix (Fin b) (Fin w) ℤ) :
    (Fin w → ZMod N) →+ (Fin b → ZMod N) where
  toFun v := A.map (Int.castRingHom (ZMod N)) *ᵥ v
  map_zero' := Matrix.mulVec_zero _
  map_add' _ _ := Matrix.mulVec_add _ _ _

theorem reducedColumnMap_split (N : ℕ) (A : Matrix (Fin b) (Fin w) ℤ)
    (B : Matrix (Fin w) (Fin b) ℤ) (h : B * A = 1) :
    Function.LeftInverse (reducedColumnMap N B) (reducedColumnMap N A) := by
  intro v
  change B.map (Int.castRingHom (ZMod N)) *ᵥ
    (A.map (Int.castRingHom (ZMod N)) *ᵥ v) = v
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, h]
  simp

theorem integral_character_column_count (A : Matrix (Fin b) (Fin w) ℤ)
    (B : Matrix (Fin w) (Fin b) ℤ) (h : B * A = 1) :
    S.index * Nat.card ↥(S ⊓ (reducedColumnMap N A).range) =
      (S ⊔ (reducedColumnMap N A).range).index * N ^ w :=
  split_character_column_count S _ _ (reducedColumnMap_split N A B h)

end
end Q484.Tensor
