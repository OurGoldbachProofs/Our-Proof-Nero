import Mathlib

namespace Q484.MovingCompare
open Matrix Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 1400000
variable {X : Type} [Fintype X] {ρ : ℕ}

private theorem split_coord {J : Type} [Fintype J] (x : EuclideanSpace ℂ J) (j : J) :
    ‖x j‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.single_le_sum (f := fun k => ‖x k‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)

private theorem split_norm (x : EuclideanSpace ℂ X) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ i, ‖x i‖ ≤ B) : ‖x‖ ≤ (Fintype.card X : ℝ) * B := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow]
  have hcard : (Fintype.card X : ℝ) ≤ (Fintype.card X : ℝ)^2 := by
    have hn : ∀ n : ℕ, n ≤ n^2 := by
      intro n
      cases n with
      | zero => simp
      | succ n => nlinarith
    exact_mod_cast hn (Fintype.card X)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (sq_nonneg B))
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)

private theorem split_pad {n : ℕ} (hn : n ≤ ρ)
    (P : Matrix X (Fin n) ℂ) (Q : Matrix (Fin n) X ℂ) (C : ℝ) (hc : 0 ≤ C)
    (hp : ∀ i j, ‖P i j‖ ≤ 1) (hq : ∀ i j, ‖Q i j‖ ≤ C) :
    ∃ (U : Matrix X (Fin ρ) ℂ) (V : Matrix (Fin ρ) X ℂ),
      P * Q = U * V ∧ (∀ i j, ‖U i j‖ ≤ 1) ∧ (∀ i j, ‖V i j‖ ≤ C) := by
  let U : Matrix X (Fin ρ) ℂ :=
    Matrix.of fun i j => if h : j.val < n then P i ⟨j.val,h⟩ else 0
  let V : Matrix (Fin ρ) X ℂ :=
    Matrix.of fun i j => if h : i.val < n then Q ⟨i.val,h⟩ j else 0
  refine ⟨U,V,?_,?_,?_⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    let f : Fin n → Fin ρ := fun k => ⟨k.val, lt_of_lt_of_le k.isLt hn⟩
    have hf : Function.Injective f := fun _ _ h =>
      Fin.ext (congrArg (fun i : Fin ρ => i.val) h)
    trans ∑ k ∈ univ.image f, U i k * V k j
    · rw [Finset.sum_image hf.injOn]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [U,V,f]
    · refine Finset.sum_subset (subset_univ _) ?_
      intro k _ hk
      have he : ¬ k.val < n := fun h =>
        hk (mem_image.mpr ⟨⟨k.val,h⟩, mem_univ _, Fin.ext rfl⟩)
      simp [U,V,he]
  · intro i j
    simp only [U, Matrix.of_apply]
    split
    · exact hp _ _
    · simp
  · intro i j
    simp only [V, Matrix.of_apply]
    split
    · exact hq _ _
    · simpa using hc

/-- Use orthonormal coordinates in the column space, then extend by zero
to a common width. This includes the zero matrix and empty state spaces. -/
theorem roundSplit (Z : Matrix X X ℂ) (hr : Z.rank ≤ ρ) (B : ℝ)
    (hb : 0 ≤ B) (hz : ∀ i j, ‖Z i j‖ ≤ B) :
    ∃ (P : Matrix X (Fin ρ) ℂ) (Q : Matrix (Fin ρ) X ℂ),
      Z = P * Q ∧ (∀ i j, ‖P i j‖ ≤ 1) ∧
        (∀ i j, ‖Q i j‖ ≤ (Fintype.card X : ℝ) * B) := by
  let e := (EuclideanSpace.equiv X ℂ).symm
  let W := (LinearMap.range Z.mulVecLin).map e.toLinearMap
  have hW : Module.finrank ℂ W ≤ ρ :=
    (e.submoduleMap (LinearMap.range Z.mulVecLin)).finrank_eq.symm.le.trans hr
  let b := stdOrthonormalBasis ℂ W
  let col (j : X) : W :=
    ⟨e (Z.mulVecLin (Pi.single j 1)), _, ⟨Pi.single j 1, rfl⟩, rfl⟩
  have hj (i j : X) : (col j).val i = Z i j := by
    change (Z *ᵥ Pi.single j 1) i = Z i j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  let P : Matrix X (Fin (Module.finrank ℂ W)) ℂ := Matrix.of fun i k => (b k).val i
  let Q : Matrix (Fin (Module.finrank ℂ W)) X ℂ := Matrix.of fun k j => b.repr (col j) k
  have he : Z = P * Q := by
    ext i j
    let ev : W →ₗ[ℂ] ℂ := {
      toFun := fun v => v.val i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    have h := congrArg ev (b.sum_repr (col j))
    simp only [map_sum, map_smul, smul_eq_mul] at h
    rw [show ev (col j) = Z i j from hj i j] at h
    rw [Matrix.mul_apply, ← h]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hP (i k) : ‖P i k‖ ≤ 1 :=
    (split_coord (b k).val i).trans (b.orthonormal.1 k).le
  have hQ (k j) : ‖Q k j‖ ≤ (Fintype.card X : ℝ) * B := by
    refine (split_coord (b.repr (col j)) k).trans ?_
    rw [b.repr.norm_map]
    exact split_norm (col j).val B hb (fun i => by rw [hj]; exact hz i j)
  obtain ⟨U,V,hu,hu',hv'⟩ := split_pad hW P Q _ (by positivity : 0 ≤ (Fintype.card X : ℝ)*B) hP hQ
  exact ⟨U,V,he.trans hu,hu',hv'⟩

end
end Q484.MovingCompare
