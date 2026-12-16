import Q484.AddChange.Torsion
import Q484.AddBounds.Restriction
import Q484.AddSection.FiniteTorsion
import Q484.Main.Corpet
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddBounds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem fixed_receiving {K I D : Type} [Field K] [NumberField K] [Fintype I] [Finite D]
    {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (i : I) (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i) ≤ V)
    (f : D → Γ(E.total.left,V)) (p : ℕ) [Fact p.Prime]
    (L : Type) [NontriviallyNormedField L] [NormedAlgebra ℚ_[p] L] [Algebra K L]
    [CharZero L] [CompleteSpace L] [IsAlgClosed L]
    (cor : corpetModel) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z}) :
    ∃ B : ℝ, 0 < B ∧ ∀ (T : E.ambientPoints L) (n : ℕ), 0 < n → ¬ p ∣ n →
      n • T = 0 → inChart ((E.project _ T).toMul.left ≫ e) i →
      ∃ hb : T.toMul.left (⊥ : PrimeSpectrum L) ∈ V,
        ∀ j, ‖ambientEval V T.toMul hb (f j)‖ ≤ B := by
  obtain ⟨c,hc,hsep⟩ := global_separation p L A e cor dense he i
  obtain ⟨B,hB,h⟩ := torsion_bounds E e he i V hV f p L c hc
  refine ⟨B,hB,?_⟩
  intro T n hn hpn hT hi
  let a := chosenChart e (E.project _ T)
  have hnT : n • E.project _ T = 0 := by rw [← map_nsmul,hT,map_zero]
  exact h T a n hpn hT (hsep _ n hn hnT hi a.coord a.normed)

end Q484.AddBounds
