import Q484.Rank.ProjectedLog
import Q484.Curve.HighFactors

namespace Q484.Curve
open Module

private theorem kill_vector {ρ : Type*} [Fintype ρ] (v : ρ → ℚ) (hv : v ≠ 0) :
    ∃ q : Matrix (Fin (Fintype.card ρ - 1)) ρ ℚ,
      Function.Surjective (Rank.rationalProjection ℚ q) ∧ q.mulVec v = 0 := by
  classical
  let S := Submodule.span ℚ {v}
  have d := Submodule.finrank_quotient_add_finrank S
  have hs : finrank ℚ S = 1 := finrank_span_singleton hv
  rw [hs, Module.finrank_pi] at d
  let e := (finBasisOfFinrankEq ℚ ((ρ → ℚ) ⧸ S) (show finrank ℚ ((ρ → ℚ) ⧸ S) =
    Fintype.card ρ - 1 by omega)).equivFun
  let T := e.toLinearMap.comp S.mkQ
  refine ⟨T.toMatrix', ?_, ?_⟩
  · have he : Rank.rationalProjection ℚ T.toMatrix' = T := by
      apply LinearMap.ext
      intro x
      funext i
      change ((T.toMatrix'.map (algebraMap ℚ ℚ)).mulVec x) i = T x i
      simp
    rw [he]
    exact e.surjective.comp S.mkQ_surjective
  · change T.toMatrix'.toLin' v = 0
    rw [Matrix.toLin'_toMatrix']
    have h : S.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero S).mpr
      (Submodule.subset_span (Set.mem_singleton _))
    simp [T, h]

theorem low_factor_no_rational {D M ι ρ K : Type*} [DivisionRing D] [Algebra ℚ D]
    [AddCommGroup M] [Module ℚ M] [Module D M] [IsScalarTower ℚ D M]
    [FiniteDimensional ℚ M] [Fintype ι] [Fintype ρ] [Field K] [CharZero K]
    [Module D (ρ → ℚ)] [IsScalarTower ℚ D (ρ → ℚ)]
    (b : Basis ι D M) (A : D → Matrix ρ ρ ℚ)
    (hA : ∀ (d : D) (v : ρ → ℚ) (r : ρ), (d • v) r = ∑ s, A d r s * v s)
    (L : M →ₗ[ℚ] (ρ → K))
    (hL : ∀ (d : D) (v : M) (r : ρ),
      L (d • v) r = ∑ s, algebraMap ℚ K (A d r s) * L v s)
    (hx : AlgebraicIndependent ℚ (fun z : ι × ρ => L (b z.1) z.2))
    (U : Submodule ℚ M) (low : finrank ℚ U < Fintype.card ρ)
    (v : ρ → ℚ) (mem : algebraMap ℚ K ∘ v ∈ Submodule.span K (L '' (U : Set M))) :
    v = 0 := by
  classical
  by_contra h
  obtain ⟨q, hq, hv⟩ := kill_vector v h
  let W := Submodule.span K (L '' (U : Set M))
  let P := (q.map (algebraMap ℚ K)).mulVecLin
  let T := P.comp W.subtype
  have dim := Rank.projected_rank_of_joint_independence b A hA L hL hx q hq U
  rw [Fintype.card_fin, min_eq_left (Nat.le_sub_one_of_lt low)] at dim
  have bound : Submodule.span K (((Rank.rationalProjection K q).comp L) '' (U : Set M)) ≤
      LinearMap.range T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx', rfl⟩
    exact ⟨⟨L x, Submodule.subset_span ⟨x, hx', rfl⟩⟩, rfl⟩
  have le := Submodule.finrank_mono bound
  rw [dim] at le
  have hd : finrank K W = finrank ℚ U :=
    (Rank.rank_of_joint_independence b A hA L hL hx U).trans (min_eq_left low.le)
  have d := T.finrank_range_add_finrank_ker
  have hk : finrank K (LinearMap.ker T) = 0 := by omega
  have hzker : LinearMap.ker T = ⊥ :=
    (Submodule.eq_of_le_of_finrank_eq (bot_le : ⊥ ≤ LinearMap.ker T) (by simp [hk])).symm
  have hi := LinearMap.ker_eq_bot.mp hzker
  have hz : T ⟨_,mem⟩ = 0 := by
    ext i
    change ((q.map (algebraMap ℚ K)).mulVec (algebraMap ℚ K ∘ v)) i = 0
    simpa [Matrix.mulVec, dotProduct] using congrArg (algebraMap ℚ K) (congrFun hv i)
  have he := hi (hz.trans (map_zero T).symm)
  apply h
  ext i
  apply (algebraMap ℚ K).injective
  simpa using congrFun (congrArg Subtype.val he) i

theorem low_factor_no_algebraic {D M ι ρ K : Type*} [DivisionRing D] [Algebra ℚ D]
    [AddCommGroup M] [Module ℚ M] [Module D M] [IsScalarTower ℚ D M]
    [FiniteDimensional ℚ M] [Fintype ι] [Fintype ρ] [Field K] [CharZero K]
    [Module D (ρ → ℚ)] [IsScalarTower ℚ D (ρ → ℚ)]
    (b : Basis ι D M) (A : D → Matrix ρ ρ ℚ)
    (hA : ∀ (d : D) (v : ρ → ℚ) (r : ρ), (d • v) r = ∑ s, A d r s * v s)
    (L : M →ₗ[ℚ] (ρ → K))
    (hL : ∀ (d : D) (v : M) (r : ρ),
      L (d • v) r = ∑ s, algebraMap ℚ K (A d r s) * L v s)
    (hx : AlgebraicIndependent ℚ (fun z : ι × ρ => L (b z.1) z.2))
    (U : Submodule ℚ M) (low : finrank ℚ U < Fintype.card ρ)
    {E : Type*} [Field E] [CharZero E] [Algebra E K] [IsScalarTower ℚ E K]
    (fixed : ∀ z : E, (∀ σ : E ≃ₐ[ℚ] E, σ z = z) → ∃ q : ℚ, algebraMap ℚ E q = z)
    (V : Submodule E (ρ → E))
    (stable : ∀ (σ : E ≃ₐ[ℚ] E) v, v ∈ V → σ ∘ v ∈ V)
    (inside : ∀ v ∈ V, algebraMap E K ∘ v ∈ Submodule.span K (L '' (U : Set M))) :
    V = ⊥ := by
  by_contra h
  obtain ⟨v, hv, hn, q, rfl⟩ := rational_vector_of_stable fixed V stable h
  have hm := inside _ hv
  have he : algebraMap E K ∘ (algebraMap ℚ E ∘ q) = algebraMap ℚ K ∘ q := by
    funext j
    exact (IsScalarTower.algebraMap_apply ℚ E K (q j)).symm
  rw [he] at hm
  have hq := low_factor_no_rational b A hA L hL hx U low q hm
  apply hn
  ext i
  simp [hq]

end Q484.Curve

