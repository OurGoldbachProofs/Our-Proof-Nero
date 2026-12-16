import Mathlib

namespace Q473Plus.Effect.Coleman

variable {W E : Type*} [AddCommGroup W] [Module ℚ W] [AddCommGroup E]

noncomputable def conjugated (T U f : W ≃ₗ[ℚ] W) : W ≃ₗ[ℚ] W :=
  T.symm.trans (f.trans U)

theorem conjugated_isometry (T U f : W ≃ₗ[ℚ] W) (Q : W → ℝ)
    (iso : ∀ x, Q (U (f x)) = Q (T x)) (x : W) :
    Q (conjugated T U f x) = Q x :=
  (iso (T.symm x)).trans (congrArg Q (T.apply_symm_apply x))

theorem conjugated_integral (T U f : W ≃ₗ[ℚ] W) (L : AddSubgroup W)
    (p q : ℕ) (left : ∀ x ∈ L, p • T.symm x ∈ L)
    (right : ∀ x ∈ L, q • U x ∈ L) (h : ∀ x ∈ L, f x ∈ L)
    (x : W) (hx : x ∈ L) : (p*q) • conjugated T U f x ∈ L := by
  have hh := right _ (h _ (left x hx))
  rw [map_nsmul, map_nsmul, ← mul_smul, Nat.mul_comm] at hh
  exact hh

def slice (T : W ≃ₗ[ℚ] W) (L : AddSubgroup W) (S : Submodule ℚ W) : AddSubgroup W :=
  L.map T.toLinearMap.toAddMonoidHom ⊓ S.toAddSubgroup

theorem slice_iff (T : W ≃ₗ[ℚ] W) (L : AddSubgroup W) (S : Submodule ℚ W)
    (x : W) : x ∈ slice T L S ↔ T.symm x ∈ L ∧ x ∈ S := by
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,hs⟩
    exact ⟨by simpa using hy, hs⟩
  · rintro ⟨hl,hs⟩
    exact ⟨⟨T.symm x, hl, T.apply_symm_apply x⟩,hs⟩

theorem maps_slice (T U f : W ≃ₗ[ℚ] W) (L : AddSubgroup W) (S : Submodule ℚ W)
    (hf : ∀ x, f x ∈ L ↔ x ∈ L)
    (hs : S.map (conjugated T U f).toLinearMap = S) (x : W) :
    conjugated T U f x ∈ slice U L S ↔ x ∈ slice T L S := by
  rw [slice_iff, slice_iff]
  have hm : conjugated T U f x ∈ S ↔ x ∈ S := by
    constructor
    · intro hx
      rw [← hs] at hx
      obtain ⟨y,hy,hyx⟩ := hx
      exact (conjugated T U f).injective hyx ▸ hy
    · intro hx
      rw [← hs]
      exact ⟨x,hx,rfl⟩
  rw [hm]
  change U.symm (U (f (T.symm x))) ∈ L ∧ x ∈ S ↔ _
  rw [U.symm_apply_apply, hf]

noncomputable def sliceEquiv (T U f : W ≃ₗ[ℚ] W) (L : AddSubgroup W)
    (S : Submodule ℚ W) (hf : ∀ x, f x ∈ L ↔ x ∈ L)
    (hs : S.map (conjugated T U f).toLinearMap = S) :
    slice T L S ≃+ slice U L S where
  toFun x := ⟨conjugated T U f x, (maps_slice T U f L S hf hs x).mpr x.property⟩
  invFun y := ⟨(conjugated T U f).symm y,
    (maps_slice T U f L S hf hs _).mp (by rw [LinearEquiv.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (LinearEquiv.symm_apply_apply _ _)
  right_inv y := Subtype.ext (LinearEquiv.apply_symm_apply _ _)
  map_add' x y := Subtype.ext (map_add (conjugated T U f) x.val y.val)

end Q473Plus.Effect.Coleman
