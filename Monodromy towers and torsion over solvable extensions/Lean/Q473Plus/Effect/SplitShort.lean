import Mathlib
namespace Q473Plus.Effect.Coleman
open Module

variable {X : Type*} [AddCommGroup X] [Module ℚ X]

theorem split_short (L : AddSubgroup X) [Module.Finite ℤ L] (S : Submodule ℚ X)
    (h : ∃ x ∈ L, x ∉ S) :
    (∃ π : L →+ (L ⊓ S.toAddSubgroup : AddSubgroup X),
      ∀ x : L, x.val ∈ S → (π x).val = x.val) ∧
    (∃ (φ : L →+ ℤ) (z : L), (∀ x : L, x.val ∈ S → φ x = 0) ∧ φ z = -1) := by
  let f := (S.mkQ.toAddMonoidHom.comp L.subtype).toIntLinearMap
  let q := f.rangeRestrict
  have ker (x : L) : q x = 0 ↔ x.val ∈ S := by
    rw [← Subtype.val_inj]
    change S.mkQ x.val = 0 ↔ _
    exact Submodule.Quotient.mk_eq_zero S
  haveI : Module.Finite ℤ (LinearMap.range f) := Module.Finite.range f
  haveI : Module.IsTorsionFree ℤ (LinearMap.range f) := by
    apply Module.isTorsionFree_iff_smul_eq_zero.mpr
    intro a y hy
    have hu : a • y.val = (0 : X ⧸ S) := congrArg Subtype.val hy
    rw [← Int.cast_smul_eq_zsmul ℚ] at hu
    rcases smul_eq_zero.mp hu with h | h
    · left
      exact_mod_cast h
    · exact Or.inr (Subtype.ext h)
  haveI : Module.Free ℤ (LinearMap.range f) := Module.free_of_finite_type_torsion_free'
  obtain ⟨g,hg⟩ := q.exists_rightInverse_of_surjective f.range_rangeRestrict
  have sec (x : LinearMap.range f) : q (g x) = x := LinearMap.congr_fun hg x
  constructor
  · let u := (LinearMap.id : L →ₗ[ℤ] L) - g.comp q
    have hu (x : L) : (u x).val ∈ S := by
      apply (ker _).mp
      change q (x - g (q x)) = 0
      rw [map_sub, sec, sub_self]
    refine ⟨(L.subtype.comp u.toAddMonoidHom).codRestrict (L ⊓ S.toAddSubgroup)
      (fun x => ⟨(u x).property,hu x⟩), ?_⟩
    intro x hx
    change (x - g (q x)).val = x.val
    rw [(ker x).mpr hx, map_zero, sub_zero]
  · obtain ⟨x,hx,hxs⟩ := h
    have hn : q ⟨x,hx⟩ ≠ 0 := mt (ker _).mp hxs
    let b := Module.Free.chooseBasis ℤ (LinearMap.range f)
    obtain ⟨j,hj⟩ : ∃ j, b.repr (q ⟨x,hx⟩) j ≠ 0 := by
      by_contra! hh
      apply hn
      apply b.repr.injective
      ext j
      rw [map_zero]
      exact hh j
    refine ⟨((b.coord j).comp q).toAddMonoidHom,g (-(b j)),?_,?_⟩
    · intro y hy
      change b.coord j (q y) = 0
      rw [(ker y).mpr hy, map_zero]
    · change b.coord j (q (g (-(b j)))) = -1
      rw [sec, map_neg]
      simp

end Q473Plus.Effect.Coleman

