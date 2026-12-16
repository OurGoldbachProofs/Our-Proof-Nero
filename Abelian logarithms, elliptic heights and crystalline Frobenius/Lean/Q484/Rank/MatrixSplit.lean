import Mathlib

namespace Q484.Rank
open Module
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

theorem rankFactor (A : Matrix I J K) :
    ∃ (U : Matrix I (Fin A.rank) K) (V : Matrix (Fin A.rank) J K)
      (W : Matrix (Fin A.rank) I K) (R : Matrix J (Fin A.rank) K),
      U * V = A ∧ W * A = V ∧ V * R = 1 := by
  classical
  let f := A.mulVecLin
  let e : LinearMap.range f ≃ₗ[K] (Fin A.rank → K) :=
    (finBasis K (LinearMap.range f)).equivFun
  let u := (LinearMap.range f).subtype.comp e.symm.toLinearMap
  let v := e.toLinearMap.comp f.rangeRestrict
  have hu : Function.Injective u := Subtype.val_injective.comp e.symm.injective
  have hv : Function.Surjective v := e.surjective.comp
    (LinearMap.range_eq_top.mp f.range_rangeRestrict)
  obtain ⟨w,hw⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  obtain ⟨r,hr⟩ := v.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hv)
  have huv : u.comp v = f := by
    apply LinearMap.ext
    intro x
    change (e.symm (e (f.rangeRestrict x))).val = f x
    rw [e.symm_apply_apply]
    rfl
  refine ⟨LinearMap.toMatrix' u, LinearMap.toMatrix' v, LinearMap.toMatrix' w,
    LinearMap.toMatrix' r, ?_, ?_, ?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
    exact huv
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
    change w.comp f = v
    rw [← huv, ← LinearMap.comp_assoc, hw, LinearMap.id_comp]
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact hr

theorem matrixSplit (A : Matrix I J K) : ∃ B : Matrix J I K, A * B * A = A := by
  obtain ⟨U,V,W,R,hU,hW,hR⟩ := rankFactor A
  refine ⟨R * W, ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hW]
  conv_lhs => lhs; rw [← hU]
  rw [← Matrix.mul_assoc, Matrix.mul_assoc U V R, hR, Matrix.mul_one, hU]

theorem matrixRightInverse [DecidableEq I] (A : Matrix I J K) (h : A.rank = Fintype.card I) :
    ∃ B : Matrix J I K, A * B = 1 := by
  classical
  have hs : Function.Surjective A.mulVecLin := Matrix.mulVec_surjective_iff_rank_eq_card.mpr h
  obtain ⟨g,hg⟩ := A.mulVecLin.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  refine ⟨LinearMap.toMatrix' g, Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
  exact hg

theorem matrixQuotient (S : Submodule K (J → K)) :
    ∃ (n : ℕ) (A : Matrix (Fin n) J K),
      LinearMap.ker A.mulVecLin = S ∧ Function.Surjective A.mulVecLin := by
  classical
  let e := (finBasis K ((J → K) ⧸ S)).equivFun
  let f := e.toLinearMap.comp S.mkQ
  refine ⟨_, LinearMap.toMatrix' f, ?_⟩
  rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  refine ⟨?_, e.surjective.comp S.mkQ_surjective⟩
  ext x
  change e (S.mkQ x) = 0 ↔ x ∈ S
  rw [map_eq_zero_iff e e.injective]
  exact Submodule.Quotient.mk_eq_zero S

end Q484.Rank
