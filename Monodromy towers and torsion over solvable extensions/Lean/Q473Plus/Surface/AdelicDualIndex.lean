import Q473Plus.Surface.FixedOpen
namespace Q473Plus.Surface
open Matrix

noncomputable def fourDual (p : ℕ) [Fact p.Prime] : standardFour ℤ_[p] ≃* standardFour ℤ_[p] where
  toFun g := ⟨matrixInverseTranspose _ _ g.val,
    (standardFour_mem _).mpr ((standardFour_dual p g.val).mp g.property)⟩
  invFun g := ⟨matrixInverseTranspose _ _ g.val,
    (standardFour_mem _).mpr ((standardFour_dual p g.val).mp g.property)⟩
  left_inv g := Subtype.ext (matrixInverseTranspose_involutive _ _ g.val)
  right_inv g := Subtype.ext (matrixInverseTranspose_involutive _ _ g.val)
  map_mul' g h := Subtype.ext (map_mul (matrixInverseTranspose _ _) g.val h.val)

noncomputable def adelicFourDual : (∀ p, fourFactor p) ≃* (∀ p, fourFactor p) where
  toFun g p h := letI := h.down; fourDual p (g p h)
  invFun g p h := letI := h.down; (fourDual p).symm (g p h)
  left_inv g := by
    funext p h
    letI := h.down
    exact (fourDual p).symm_apply_apply _
  right_inv g := by
    funext p h
    letI := h.down
    exact (fourDual p).apply_symm_apply _
  map_mul' g k := by
    funext p h
    letI := h.down
    exact map_mul (fourDual p) (g p h) (k p h)

theorem adelic_four_dual_index {G : Type*} [Group G] (ρ : G →* ∀ p, fourFactor p) :
    (adelicFourDual.toMonoidHom.comp ρ).range.index = ρ.range.index := by
  have e : (adelicFourDual.toMonoidHom.comp ρ).range =
      ρ.range.map adelicFourDual.toMonoidHom := by
    ext x
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨_,⟨g,rfl⟩,rfl⟩
    · rintro ⟨_,⟨g,rfl⟩,rfl⟩
      exact ⟨g,rfl⟩
  rw [e]
  exact ρ.range.index_map_equiv adelicFourDual
end Q473Plus.Surface
