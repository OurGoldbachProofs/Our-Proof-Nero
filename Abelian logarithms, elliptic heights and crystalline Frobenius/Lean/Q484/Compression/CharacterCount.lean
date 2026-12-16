import Q484.Compression.Fibers

namespace Q484.Compression

section MultiplicativeCharacters
variable {G : Type*} [CommGroup G] [Finite G] (H : Subgroup G)

theorem complexCharacterRestriction_surjective :
    Function.Surjective (characterRestriction (C := ℂˣ) H) :=
  MonoidHom.domRestrict_surjective ℂ H

theorem complexCharacter_card (A : Type*) [CommGroup A] [Finite A] :
    Nat.card (A →* ℂˣ) = Nat.card A :=
  CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A ℂ

theorem complexCharacterBlock_card (φ : H →* ℂˣ)
    {d m N w : ℕ} (hsize : Nat.card G = N ^ w)
    (hm : m * Nat.card H = d * N ^ w) :
    Nat.card (Fin d × {χ : G →* ℂˣ // characterRestriction H χ = φ}) = m :=
  characterBlock_card H (complexCharacterRestriction_surjective H)
    (complexCharacter_card G) (complexCharacter_card H) φ hsize hm

end MultiplicativeCharacters

section AdditiveCharacters
variable {G : Type*} [AddCommGroup G] (H : AddSubgroup G)

noncomputable def complexAddCharEquiv (A : Type*) [AddCommGroup A] :
    AddChar A ℂ ≃ (Multiplicative A →* ℂˣ) :=
  AddChar.toMonoidHomEquiv.trans MonoidHom.toHomUnitsMulEquiv.toEquiv

noncomputable def complexAddCharRestriction (χ : AddChar G ℂ) : AddChar H ℂ where
  toFun x := χ x.val
  map_zero_eq_one' := χ.map_zero_eq_one
  map_add_eq_mul' x y := χ.map_add_eq_mul x.val y.val

theorem complexAddCharRestriction_eq (χ : AddChar G ℂ) :
    complexAddCharEquiv H (complexAddCharRestriction H χ) =
      characterRestriction H.toSubgroup (complexAddCharEquiv G χ) := by
  apply MonoidHom.ext
  intro x
  apply Units.ext
  rfl

variable [Finite G]

theorem complexAddChar_card : Nat.card (AddChar G ℂ) = Nat.card G := by
  letI := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]

theorem complexAddCharRestriction_surjective :
    Function.Surjective (complexAddCharRestriction H) := by
  intro φ
  obtain ⟨ψ, hψ⟩ := complexCharacterRestriction_surjective H.toSubgroup
    (complexAddCharEquiv H φ)
  refine ⟨(complexAddCharEquiv G).symm ψ, (complexAddCharEquiv H).injective ?_⟩
  rw [complexAddCharRestriction_eq, Equiv.apply_symm_apply]
  exact hψ

/-- Lines 690–694 for complex additive characters, with duality discharged. -/
theorem complexAddCharBlock_card (φ : AddChar H ℂ)
    {d m N w : ℕ} (hsize : Nat.card G = N ^ w)
    (hm : m * Nat.card H = d * N ^ w) :
    Nat.card (Fin d × {χ : AddChar G ℂ // complexAddCharRestriction H χ = φ}) = m := by
  let e : {χ : AddChar G ℂ // complexAddCharRestriction H χ = φ} ≃
      {χ : Multiplicative G →* ℂˣ //
        characterRestriction H.toSubgroup χ = complexAddCharEquiv H φ} :=
    Equiv.subtypeEquiv (complexAddCharEquiv G) (fun χ => by
      change complexAddCharRestriction H χ = φ ↔
        characterRestriction H.toSubgroup (complexAddCharEquiv G χ) = complexAddCharEquiv H φ
      rw [← complexAddCharRestriction_eq]
      exact (complexAddCharEquiv H).injective.eq_iff.symm)
  exact (Nat.card_congr (Equiv.prodCongr (Equiv.refl (Fin d)) e)).trans
    (complexCharacterBlock_card H.toSubgroup (complexAddCharEquiv H φ) hsize hm)

end AdditiveCharacters
end Q484.Compression
