import Q484.Rank.ProjectedLog
import Q484.Rank.Rationalization
import Q484.Rank.IntegralRank
import Q484.Rank.Generators
import Q484.Rank.Tensor

namespace Q484.Rank
open Module

variable {D M ι ρ K G T : Type*} [DivisionRing D] [Algebra ℚ D]
  [Fintype ι] [Fintype ρ] [Field K] [CharZero K]
  [Module D (ρ → ℚ)] [IsScalarTower ℚ D (ρ → ℚ)]
  [AddCommGroup G] [AddCommGroup T]

theorem projected_integral_rank
    [AddCommGroup M] [Module ℚ M] [Module D M] [IsScalarTower ℚ D M]
    [FiniteDimensional ℚ M]
    (b : Basis ι D M) (A : D → Matrix ρ ρ ℚ)
    (hA : ∀ (d : D) (v : ρ → ℚ) (r : ρ), (d • v) r = ∑ s, A d r s * v s)
    (L : M →ₗ[ℚ] (ρ → K))
    (hL : ∀ (d : D) (v : M) (r : ρ),
      L (d • v) r = ∑ s, algebraMap ℚ K (A d r s) * L v s)
    (hx : AlgebraicIndependent ℚ (fun z : ι × ρ => L (b z.1) z.2))
    (r : G →+ M) (e : G →+ T) (log : T →+ (ρ → K))
    (he : ∀ x, log (e x) = L (r x)) (Γ : AddSubgroup G)
    {m : ℕ} (v : Fin m → Γ)
    (hind : LinearIndependent ℚ (fun i => r (v i : G)))
    (hgen : ∀ x : Γ, ∃ a : ℤ, a ≠ 0 ∧ a • x ∈ Submodule.span ℤ (Set.range v))
    (n : ℕ) (q : Matrix (Fin n) ρ ℚ) (hq : Function.Surjective (rationalProjection ℚ q)) :
    finrank K (Submodule.span K (Set.range fun x : Γ =>
      rationalProjection K q (log (e x.val)))) = min n (finrank ℤ Γ) := by
  have him : (Set.range fun x : Γ => rationalProjection K q (log (e x.val))) =
      (((rationalProjection K q).comp L).toAddMonoidHom.comp r) '' (Γ : Set G) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, congrArg (rationalProjection K q) (he x.val).symm⟩
    · rintro ⟨x, hx', rfl⟩
      exact ⟨⟨x, hx'⟩, congrArg (rationalProjection K q) (he x)⟩
  rw [him, ← log_span_rationalization_eq Γ r ((rationalProjection K q).comp L),
    projected_rank_of_joint_independence b A hA L hL hx q hq,
    rationalization_finrank_eq Γ r v hind hgen, integral_finrank_eq Γ r v hind hgen,
    Fintype.card_fin, min_comm]

theorem projected_tensor_rank
    [Module D (TensorProduct ℤ ℚ G)] [IsScalarTower ℚ D (TensorProduct ℤ ℚ G)]
    [FiniteDimensional ℚ (TensorProduct ℤ ℚ G)]
    (b : Basis ι D (TensorProduct ℤ ℚ G)) (A : D → Matrix ρ ρ ℚ)
    (hA : ∀ (d : D) (v : ρ → ℚ) (r : ρ), (d • v) r = ∑ s, A d r s * v s)
    (L : TensorProduct ℤ ℚ G →ₗ[ℚ] (ρ → K))
    (hL : ∀ (d : D) (v : TensorProduct ℤ ℚ G) (r : ρ),
      L (d • v) r = ∑ s, algebraMap ℚ K (A d r s) * L v s)
    (hx : AlgebraicIndependent ℚ (fun z : ι × ρ => L (b z.1) z.2))
    (e : G →+ T) (log : T →+ (ρ → K))
    (he : ∀ x, log (e x) = L (rationalTensor G x)) (Γ : AddSubgroup G)
    (n : ℕ) (q : Matrix (Fin n) ρ ℚ) (hq : Function.Surjective (rationalProjection ℚ q)) :
    finrank K (Submodule.span K (Set.range fun x : Γ =>
      rationalProjection K q (log (e x.val)))) = min n (finrank ℤ Γ) := by
  obtain ⟨m, v, hind, hgen⟩ := exists_rational_generators Γ (rationalTensor G)
    (fun y => (rationalTensor_eq_zero_iff y).mp)
  exact projected_integral_rank b A hA L hL hx (rationalTensor G) e log he Γ
    v hind hgen n q hq

end Q484.Rank
