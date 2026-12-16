import Q484.Curve.StollChartDimension
import Q484.Curve.StollIrreducible
import Q484.Curve.StollCodimension

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank TopologicalSpace Module
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]

theorem stoll_lie_dimension (K : Type) [NontriviallyNormedField K] [CharZero K]
    [CompleteSpace K] [Algebra k K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (A : AbelianVariety k) (h : 1 < finrank k (lieSpace A.variety A.origin)) :
    1 < topologicalKrullDim A.variety.left := by
  letI := stoll_variety_irreducible A
  letI := A.noetherian_space
  obtain ⟨S,cl,ne,inf⟩ := stoll_lie_large_closed K p A h
  by_contra! low
  apply inf
  exact stoll_closed_curve (fun x : A.points => pointSupport A.variety x.toMul) ⟨rfl⟩
    (fun _ _ e => Additive.toMul.injective (stoll_support_injective A.variety e))
    (stoll_support_range A.variety) low S cl ne

theorem stoll_log_rank_bound {K : Type} [Field K] [CharZero K] {n : ℕ}
    {G : Type} [AddCommGroup G] (Γ : AddSubgroup G) (L : G →+ (Fin n → K))
    [FiniteDimensional ℚ (TensorProduct ℤ ℚ Γ)] :
    finrank K (Submodule.span K (L '' (Γ : Set G))) ≤ finrank ℚ (TensorProduct ℤ ℚ Γ) := by
  let F := rationalLift (L.comp Γ.subtype)
  let U := (⊤ : Submodule ℚ (TensorProduct ℤ ℚ Γ))
  have sub : L '' (Γ : Set G) ⊆ F '' (U : Set (TensorProduct ℤ ℚ Γ)) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨rationalTensor Γ ⟨x,hx⟩,Submodule.mem_top,rationalLift_apply _ _⟩
  refine (Submodule.finrank_mono (show Submodule.span K (L '' (Γ : Set G)) ≤ Submodule.span K (F '' (U : Set (TensorProduct ℤ ℚ Γ))) from Submodule.span_mono sub)).trans ?_
  simpa [U] using (log_span_finrank_le U F).trans (min_le_left _ _)

end Q484.Curve

