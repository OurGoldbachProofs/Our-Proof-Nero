import Q484.Height.RootBasis

namespace Q484.Height

variable {A Γ L : Type*} [AddCommGroup A] [Group Γ] [Field L]
  [CharZero L] [IsAlgClosed L] [DistribMulAction Γ A]
  [DistribMulAction Γ (Additive Lˣ)]

/-- One nonzero value of an equivariant Weil pairing generates all prime-order
roots of unity. -/
theorem root_fixed (N : ℕ) [Fact N.Prime]
    (e : killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ)))
    (x y : killedBy N A) (hne : e x y ≠ 0)
    (fixed : ∀ (g : Γ) u, torsionTranslate N g u = (u : killedBy N A))
    (equiv : ∀ (g : Γ) u v, torsionTranslate N g (e u v) =
      e (torsionTranslate N g u) (torsionTranslate N g v))
    (g : Γ) (z : killedBy N (Additive Lˣ)) :
    torsionTranslate N g z = z := by
  let b := rootBasis N L
  have hn : b (e x y) ≠ 0 := fun h => hne (b.injective (h.trans (map_zero b).symm))
  obtain ⟨m,hm⟩ := ZMod.intCast_surjective (b z / b (e x y))
  have hz : z = m • e x y := by
    apply b.injective
    rw [map_zsmul, zsmul_eq_mul, hm, div_mul_cancel₀ _ hn]
  have he : torsionTranslate N g (e x y) = e x y := by
    rw [equiv, fixed g x, fixed g y]
  have he' : g • (e x y).val = (e x y).val := congrArg Subtype.val he
  rw [hz]
  apply Subtype.ext
  change g • (m • (e x y).val) = m • (e x y).val
  rw [smul_comm g m, he']

end Q484.Height
