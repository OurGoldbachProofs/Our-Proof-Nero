import Mathlib

namespace Q484.CrystalFull
open IsLocalRing

variable {K : Type*} [Field K] [CharZero K]

noncomputable def valuation_ring_transport (V W : ValuationSubring K) (g : K ≃ₐ[ℚ] K)
    (h : ∀ x : K, x ∈ V ↔ g x ∈ W) : V ≃+* W where
  toFun x := ⟨g x.val,(h x.val).mp x.property⟩
  invFun y := ⟨g.symm y.val,(h _).mpr (by rw [g.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x.val)
  right_inv y := Subtype.ext (g.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add g x.val y.val)
  map_mul' x y := Subtype.ext (map_mul g x.val y.val)

theorem valuation_ring_transport_squares (V W : ValuationSubring K) (g : K ≃ₐ[ℚ] K)
    (h : ∀ x : K, x ∈ V ↔ g x ∈ W) :
    ∃ (σ : V ≃+* W) (ρ : ResidueField V ≃+* ResidueField W),
      (residue W).comp σ.toRingHom = ρ.toRingHom.comp (residue V) ∧
      W.toSubring.subtype.comp σ.toRingHom = g.toRingEquiv.toRingHom.comp V.toSubring.subtype := by
  let σ := valuation_ring_transport V W g h
  exact ⟨σ,ResidueField.mapEquiv σ,RingHom.ext fun _ => rfl,RingHom.ext fun _ => rfl⟩

end Q484.CrystalFull
