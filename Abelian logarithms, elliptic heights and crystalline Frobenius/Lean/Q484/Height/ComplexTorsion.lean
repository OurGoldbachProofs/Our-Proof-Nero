import Q484.Height.VectorTorsion

namespace Q484.Height

variable {A C : Type*} [AddCommGroup A] [AddCommGroup C]
  (N : ℕ) (hn : N ≠ 0) (m : A →+ C) (hm : Function.Injective m)
  (ha : Nat.card (killedBy N A) = N ^ 2) (hc : Nat.card (killedBy N C) = N ^ 2)

include hn hm ha hc in
theorem complexTorsion_bijective : Function.Bijective (torsionProjection N m) := by
  letI : Finite (killedBy N A) := Nat.finite_of_card_ne_zero (by rw [ha]; exact pow_ne_zero _ hn)
  letI : Finite (killedBy N C) := Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ hn)
  letI := Fintype.ofFinite (killedBy N A)
  letI := Fintype.ofFinite (killedBy N C)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨fun x y h => Subtype.ext (hm (congrArg Subtype.val h)), ?_⟩
  simpa only [Nat.card_eq_fintype_card] using ha.trans hc.symm

/-- With the two geometric torsion counts (Milne, Remark 8.4), scalar
extension of points identifies the full torsion groups. -/
noncomputable def complexTorsionEquiv : killedBy N A ≃+ killedBy N C :=
  AddEquiv.ofBijective (torsionProjection N m) (complexTorsion_bijective N hn m hm ha hc)

theorem complexTorsionEquiv_apply (a : killedBy N A) :
    (complexTorsionEquiv N hn m hm ha hc a).val = m a.val := rfl

theorem complexTorsionEquiv_symm (c : killedBy N C) :
    m ((complexTorsionEquiv N hn m hm ha hc).symm c).val = c.val :=
  congrArg Subtype.val ((complexTorsionEquiv N hn m hm ha hc).apply_symm_apply c)

theorem complexTorsionEquiv_equivariant {Γ : Type*} [Group Γ]
    [DistribMulAction Γ A] [DistribMulAction Γ C]
    (comm : ∀ (g : Γ) a, m (g • a) = g • m a) (g : Γ) (a : killedBy N A) :
    complexTorsionEquiv N hn m hm ha hc (torsionTranslate N g a) =
      torsionTranslate N g (complexTorsionEquiv N hn m hm ha hc a) :=
  Subtype.ext (comm g a.val)

theorem complexTorsion_card_of_basis (basis : killedBy N C ≃+ (ZMod N × ZMod N))
    (hN : N ≠ 0) : Nat.card (killedBy N C) = N ^ 2 := by
  letI : NeZero N := ⟨hN⟩
  rw [Nat.card_congr basis.toEquiv, Nat.card_prod, Nat.card_eq_fintype_card,
    ZMod.card, pow_two]

end Q484.Height
