import Q484.Rank.Dense
import Q484.Rank.Integration

namespace Q484.Rank
open Module

/-- §11. P is the group of geometric points. Rationalized rational points M
embed into rationalized geometric points V. The geometric detector is obtained
from Milne Prop. 12.1 and projection to one factor. The independence input is
Theorem 1.1 for the product, restricted to the ordinary log coordinates. -/
theorem rank_from_component
    {D M V ι ρ K P C : Type*} [DivisionRing D] [Algebra ℚ D] [CharZero D]
    [AddCommGroup M] [Module ℚ M] [Module D M] [IsScalarTower ℚ D M]
    [FiniteDimensional ℚ M] [Fintype ι] [Fintype ρ] [Field K] [CharZero K]
    [AddCommGroup V] [Module D V]
    [Module D (ρ → ℚ)] [IsScalarTower ℚ D (ρ → ℚ)]
    [AddCommGroup P] [AddCommGroup C] [Finite C]
    (b : Basis ι D M) (A : D → Matrix ρ ρ ℚ)
    (hA : ∀ (d : D) (v : ρ → ℚ) (r : ρ),
      (d • v) r = ∑ s, A d r s * v s)
    (L : M →ₗ[ℚ] (ρ → K))
    (hL : ∀ (d : D) (v : M) (r : ρ),
      L (d • v) r = ∑ s, algebraMap ℚ K (A d r s) * L v s)
    (H B : AddSubgroup (ι → P)) (x : H) (π : H →+ C)
    (hker : ∀ y : H, π y = 0 → (y : ι → P) ∈ B)
    (r : P →+ V) (j : M →ₗ[D] V) (hj : Function.Injective j)
    (hb : ∀ i, r ((x : ι → P) i) = j (b i))
    (maps : Set ((ι → P) →+ P))
    (detector : B ≠ ⊤ → ∃ f ∈ maps, f ≠ 0 ∧ ∀ y ∈ B, f y = 0)
    (row : ∀ f ∈ maps, f ≠ 0 → ∃ c : ι → D, c ≠ 0 ∧
      ∀ y : ι → P, r (f y) = ∑ i, c i • r (y i))
    (hBH : B ≤ H)
    (joint : H = ⊤ → AlgebraicIndependent ℚ (fun z : ι × ρ => L (b z.1) z.2))
    (U : Submodule ℚ M) :
    finrank K (Submodule.span K (L '' (U : Set M))) =
      min (finrank ℚ U) (Fintype.card ρ) := by
  have hi : LinearIndependent D (fun i => r ((x : ι → P) i)) := by
    simp only [hb]
    exact b.linearIndependent.map' j (LinearMap.ker_eq_bot.mpr hj)
  have hB := component_eq_top_of_detector x π hker r hi maps detector row
  have hH : H = ⊤ := top_unique (hB ▸ hBH)
  exact rank_of_joint_independence b A hA L hL (joint hH) U

end Q484.Rank
