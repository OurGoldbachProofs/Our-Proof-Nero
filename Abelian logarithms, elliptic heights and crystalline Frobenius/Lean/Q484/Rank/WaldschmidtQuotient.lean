import Q484.Rank.WaldschmidtPosition
import Q484.Rank.MatrixSplit

namespace Q484.Rank
open Matrix Module Q484.Geometry
open scoped CategoryTheory.MonObj

variable {ρ : Type} [Fintype ρ]

/-- Scalar extension of a rational subspace in the chosen tangent coordinates. -/
noncomputable def rationalSubspace (K : Type) [Field K] [CharZero K]
    (U : Submodule ℚ (ρ → ℚ)) : Submodule K (ρ → K) :=
  Submodule.span K ((fun x : ρ → ℚ => fun i => algebraMap ℚ K (x i)) '' (U : Set (ρ → ℚ)))

theorem rationalSubspace_ker (K : Type) [Field K] [CharZero K] {n : ℕ}
    (q : Matrix (Fin n) ρ ℚ) (hs : Function.Surjective q.mulVecLin) :
    rationalSubspace K (LinearMap.ker q.mulVecLin) =
      LinearMap.ker (q.map (algebraMap ℚ K)).mulVecLin := by
  classical
  let f := algebraMap ℚ K
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change q *ᵥ x = 0 at hx
    change q.map f *ᵥ (f ∘ x) = 0
    funext j
    rw [← RingHom.map_mulVec, hx, Pi.zero_apply, map_zero, Pi.zero_apply]
  · obtain ⟨D,hD⟩ := matrixRightInverse q (Matrix.mulVec_surjective_iff_rank_eq_card.mp hs)
    let P := (1 : Matrix ρ ρ ℚ) - D * q
    have hp : q * P = 0 := by
      rw [show P = 1 - D * q from rfl, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        hD, Matrix.one_mul, sub_self]
    have hm : P.map f = 1 - D.map f * q.map f := by
      ext i j
      simp only [P, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, map_sub, apply_ite,
        map_one, map_zero, RingHom.map_matrix_mul]
    have hr : LinearMap.range (P.map f).mulVecLin ≤
        rationalSubspace K (LinearMap.ker q.mulVecLin) := by
      rw [Matrix.range_mulVecLin]
      apply Submodule.span_mono
      rintro _ ⟨j,rfl⟩
      refine ⟨P.col j, ?_, rfl⟩
      change q *ᵥ P.col j = 0
      funext i
      exact congrArg (fun M : Matrix (Fin n) ρ ℚ => M i j) hp
    intro x hx
    apply hr
    change q.map f *ᵥ x = 0 at hx
    refine ⟨x, ?_⟩
    rw [Matrix.mulVecLin_apply, hm, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, sub_zero]

private theorem finrank_map_mkQ {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (U S : Submodule K V)
    (h : U = LinearMap.ker f) :
    finrank K (S.map U.mkQ) = finrank K (S.map f) := by
  let g := U.liftQ f h.le
  have hg : Function.Injective g := LinearMap.ker_eq_bot.mp (U.ker_liftQ_eq_bot' f h)
  let T := S.map U.mkQ
  have hi : Function.Injective (g.comp T.subtype) := hg.comp Subtype.val_injective
  have he : LinearMap.range (g.comp T.subtype) = S.map f := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    apply le_antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨U.mkQ x, ⟨x, hx, rfl⟩, rfl⟩
  rw [← he, LinearMap.finrank_range_of_inj hi]

set_option maxHeartbeats 800000 in
/-- §11, general position modulo an arbitrary rational subspace. -/
theorem generalPosition_quotient (p : ℕ) [Fact p.Prime] (A : AbelianVariety ℚ)
    (log : A.pointsOver ℚ_[p] →+ (ρ → ℚ_[p])) (h : generalPosition p A log)
    (Γ : AddSubgroup A.points) (U : Submodule ℚ (ρ → ℚ)) :
    finrank ℚ_[p] ((Submodule.span ℚ_[p] (Set.range (fun x : Γ =>
      log (A.extend ℚ_[p] x.val)))).map (rationalSubspace ℚ_[p] U).mkQ) =
      min (finrank ℤ Γ) (Fintype.card ρ - finrank ℚ U) := by
  obtain ⟨n,q,hq,hs⟩ := matrixQuotient U
  have he : rationalSubspace ℚ_[p] U = LinearMap.ker (q.map (algebraMap ℚ ℚ_[p])).mulVecLin :=
    hq ▸ rationalSubspace_ker ℚ_[p] q hs
  have hsur : Function.Surjective (rationalProjection ℚ q) := by
    have hm : q.map (algebraMap ℚ ℚ) = q := by ext; simp
    unfold rationalProjection
    rw [hm]
    exact hs
  have hd := q.mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_pi, Fintype.card_fin,
    hq, finrank_pi] at hd
  have hn : Fintype.card ρ - finrank ℚ U = n := by omega
  rw [finrank_map_mkQ _ _ _ he, Submodule.map_span, ← Set.range_comp, hn, min_comm]
  exact h Γ n q hsur

end Q484.Rank
