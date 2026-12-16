import Q484.Rank.Waldschmidt
import Q484.Rank.Analytic
import Q484.Rank.Rationalization

namespace Q484.Rank
open Module

/-- The local dimension in logarithmic coordinates. G is the rational
point group and T is its compact local ambient group. The basis of M
need not come from Γ, since the rank theorem applies to every subspace. -/
theorem local_log_dimension
    {D M ι ρ K G T : Type*} [DivisionRing D] [Algebra ℚ D]
    [AddCommGroup M] [Module ℚ M] [Module D M] [IsScalarTower ℚ D M]
    [FiniteDimensional ℚ M] [Fintype ι] [Fintype ρ]
    [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [Module D (ρ → ℚ)] [IsScalarTower ℚ D (ρ → ℚ)]
    [AddCommGroup G] [AddCommGroup T] [TopologicalSpace T]
    [IsTopologicalAddGroup T] [CompactSpace T]
    (b : Basis ι D M) (A : D → Matrix ρ ρ ℚ)
    (hA : ∀ (d : D) (v : ρ → ℚ) (r : ρ),
      (d • v) r = ∑ s, A d r s * v s)
    (L : M →ₗ[ℚ] (ρ → K))
    (hL : ∀ (d : D) (v : M) (r : ρ),
      L (d • v) r = ∑ s, algebraMap ℚ K (A d r s) * L v s)
    (hx : AlgebraicIndependent ℚ (fun z : ι × ρ => L (b z.1) z.2))
    (r : G →+ M) (e : G →+ T) (log : T →+ (ρ → K))
    (hlog : Continuous log) (he : ∀ x, log (e x) = L (r x))
    (Γ : AddSubgroup G) (U : AddSubgroup T) (hU : IsOpen (U : Set T))
    {n : ℕ} (v : Fin n → Γ)
    (hind : LinearIndependent ℚ (fun i => r (v i : G)))
    (hgen : ∀ x : Γ, ∃ a : ℤ, a ≠ 0 ∧ a • x ∈ Submodule.span ℤ (Set.range v)) :
    finrank K (Submodule.span K
      (log '' (closure ((Γ.map e : AddSubgroup T) : Set T) ∩ (U : Set T)))) =
      min (Fintype.card ρ) n := by
  have him : log '' ((Γ.map e : AddSubgroup T) : Set T) =
      (L.toAddMonoidHom.comp r) '' (Γ : Set G) := by
    change log '' (e '' (Γ : Set G)) = _
    rw [Set.image_image]
    exact congrArg (fun f : G → (ρ → K) => f '' (Γ : Set G)) (funext he)
  rw [log_span_closure_inter_open K log hlog (Γ.map e) U hU, him,
    ← log_span_rationalization_eq Γ r L, rank_of_joint_independence b A hA L hL hx,
    rationalization_finrank_eq Γ r v hind hgen, min_comm]

end Q484.Rank
