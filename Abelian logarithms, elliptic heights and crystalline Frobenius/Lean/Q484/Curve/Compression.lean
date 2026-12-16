import Mathlib

namespace Q484.Curve
open Module

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

theorem le_rank_iff_compression (X : Matrix I J K) (r : ℕ) :
    r ≤ X.rank ↔ ∃ (L : Matrix (Fin r) I K) (R : Matrix J (Fin r) K),
      (L * X * R).det ≠ 0 := by
  classical
  constructor
  · intro hx
    let T := X.toLin'
    let e := (finBasis K (LinearMap.range T)).equivFun
    have h : r ≤ finrank K (LinearMap.range T) := by
      exact hx
    let p := Fin.castLE h
    have hp : Function.Injective p := by
      intro i j hij
      have he := congrArg Fin.val hij
      exact Fin.ext he
    let D : (Fin (finrank K (LinearMap.range T)) → K) →ₗ[K] (Fin r → K) :=
      { toFun := fun f => f ∘ p
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have hd : Function.Surjective D := by
      intro f
      exact ⟨Function.extend p f 0, funext fun i => hp.extend_apply f 0 i⟩
    let C := D.comp (e.toLinearMap.comp T.rangeRestrict)
    have ht : Function.Surjective T.rangeRestrict := by
      rintro ⟨_, x, rfl⟩
      exact ⟨x, rfl⟩
    have hc : Function.Surjective C := hd.comp (e.surjective.comp ht)
    obtain ⟨R, hr⟩ := LinearMap.exists_rightInverse_of_surjective C
      (LinearMap.range_eq_top.mpr hc)
    have hi : Function.Injective (T.comp R) := by
      intro a b hab
      have ha : C (R a) = a := DFunLike.congr_fun hr a
      have hb : C (R b) = b := DFunLike.congr_fun hr b
      exact ha.symm.trans ((congrArg (D ∘ e) (show T.rangeRestrict (R a) =
        T.rangeRestrict (R b) from Subtype.ext hab)).trans hb)
    obtain ⟨L, hl⟩ := LinearMap.exists_leftInverse_of_injective (T.comp R)
      (LinearMap.ker_eq_bot.mpr hi)
    have hm := congrArg LinearMap.toMatrix' hl
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at hm
    change L.toMatrix' * (X.toLin'.toMatrix' * R.toMatrix') = 1 at hm
    rw [LinearMap.toMatrix'_toLin', ← Matrix.mul_assoc] at hm
    refine ⟨L.toMatrix', R.toMatrix', ?_⟩
    rw [hm, Matrix.det_one]
    exact one_ne_zero
  · rintro ⟨L, R, h⟩
    have hr := Matrix.rank_of_det_ne_zero h
    rw [Fintype.card_fin] at hr
    exact hr.symm.le.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

theorem rank_lt_iff_compression (X : Matrix I J K) (r : ℕ) :
    X.rank < r ↔ ∀ (L : Matrix (Fin r) I K) (R : Matrix J (Fin r) K),
      (L * X * R).det = 0 := by
  rw [← not_le, le_rank_iff_compression]
  simp

end Q484.Curve
