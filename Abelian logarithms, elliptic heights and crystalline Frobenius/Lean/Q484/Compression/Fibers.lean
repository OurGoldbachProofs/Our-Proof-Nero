import Mathlib

namespace Q484.Compression

variable {G C : Type*} [CommGroup G] [CommGroup C] (H : Subgroup G)

/-- Restrict multiplicative characters to the subgroup in the rectangle. -/
def characterRestriction : (G →* C) →* (H →* C) where
  toFun χ := χ.comp H.subtype
  map_one' := by ext; rfl
  map_mul' := by intros; ext; rfl

/-- Translation by a lift of the quotient of the two characters. -/
noncomputable def characterExtensionEquiv
    (hs : Function.Surjective (characterRestriction (C := C) H))
    (φ ψ : H →* C) :
    {χ : G →* C // characterRestriction H χ = φ} ≃
    {χ : G →* C // characterRestriction H χ = ψ} := by
  let lift := Classical.choose (hs (ψ / φ))
  have hl : characterRestriction H lift = ψ / φ :=
    Classical.choose_spec (hs (ψ / φ))
  exact
    { toFun := fun χ => ⟨lift * χ.val, by
        rw [map_mul, hl, χ.property, div_mul_cancel]⟩
      invFun := fun χ => ⟨χ.val / lift, by
        rw [map_div, χ.property, hl]
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, inv_inv,
          ← mul_assoc, mul_comm ψ φ, mul_assoc, mul_inv_cancel, mul_one]⟩
      left_inv := fun χ => Subtype.ext (by
        change lift * χ.val / lift = χ.val
        rw [mul_comm, mul_div_cancel_right])
      right_inv := fun χ => Subtype.ext (by
        change lift * (χ.val / lift) = χ.val
        rw [mul_comm, div_mul_cancel]) }

/-- The whole dual is a product of the subgroup dual and any one fiber. -/
noncomputable def characterRestrictionProduct
    (hs : Function.Surjective (characterRestriction (C := C) H))
    (φ : H →* C) :
    (G →* C) ≃ (H →* C) × {χ : G →* C // characterRestriction H χ = φ} :=
  (Equiv.sigmaFiberEquiv (characterRestriction (C := C) H)).symm.trans
    ((Equiv.sigmaCongrRight fun ψ => characterExtensionEquiv H hs ψ φ).trans
      { toFun := fun p => (p.1, p.2)
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := by intro p; cases p; rfl
        right_inv := by intro p; cases p; rfl })

/- Lines 690–694. External input is finite abelian duality for complex
characters (restriction is onto and each finite group has its own dual
cardinality). We allow any coefficient group satisfying these same inputs. -/
theorem characterExtension_count
    (hs : Function.Surjective (characterRestriction (C := C) H))
    (hG : Nat.card (G →* C) = Nat.card G)
    (hH : Nat.card (H →* C) = Nat.card H) (φ : H →* C) :
    Nat.card {χ : G →* C // characterRestriction H χ = φ} * Nat.card H =
      Nat.card G := by
  have h := Nat.card_congr (characterRestrictionProduct H hs φ)
  rw [Nat.card_prod, hG, hH, mul_comm] at h
  exact h.symm

theorem characterExtension_card [Finite G]
    (hs : Function.Surjective (characterRestriction (C := C) H))
    (hG : Nat.card (G →* C) = Nat.card G)
    (hH : Nat.card (H →* C) = Nat.card H) (φ : H →* C) :
    Nat.card {χ : G →* C // characterRestriction H χ = φ} =
      Nat.card G / Nat.card H := by
  rw [← characterExtension_count H hs hG hH φ,
    Nat.mul_div_cancel _ (show 0 < Nat.card H from Nat.card_pos)]

/-- A block consists of all extensions in each of the d labelled cubes. -/
theorem characterBlock_card [Finite G]
    (hs : Function.Surjective (characterRestriction (C := C) H))
    (hG : Nat.card (G →* C) = Nat.card G)
    (hH : Nat.card (H →* C) = Nat.card H) (φ : H →* C)
    {d m N w : ℕ} (hsize : Nat.card G = N ^ w)
    (hm : m * Nat.card H = d * N ^ w) :
    Nat.card (Fin d × {χ : G →* C // characterRestriction H χ = φ}) = m := by
  rw [Nat.card_prod, Nat.card_fin]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card H from Nat.card_pos)
  rw [mul_assoc, characterExtension_count H hs hG hH φ, hsize, hm]

end Q484.Compression
