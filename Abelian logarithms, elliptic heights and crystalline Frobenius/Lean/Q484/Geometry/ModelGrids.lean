import Q484.Geometry.ModelCover
import Q484.Geometry.LocalGrids
import Q484.Geometry.RegularBasis
import Q484.Geometry.ChartQuotient

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.VectorExtension
noncomputable section
variable {F K L : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [Algebra F L] [IsScalarTower F K L]
    {A : AbelianVariety K} {B : AbelianVariety F} (E : VectorExtension A)
attribute [local instance] ambientTopology AbelianVariety.ambientTopology

variable [CompleteSpace L]
theorem normalizedLog_of_number_model (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (M : Q484.Spread.Model B.variety A.variety) (h : M.respectsAdd)
    (U : A.variety.left.Opens) (he : pointSupport A.variety (0 : A.points).toMul ∈ U)
    (σ : openSource A.variety U ⟶ E.total) (hσ : σ ≫ E.projection = openArrow A.variety U)
    {n : ℕ} (C : E.parameters (Fin n)) (good : E.goodParameters C) :
    ∃ log : E.points →+ (Fin n → L), E.normalizedLog p C log := by
  have := E.ambientTopologicalAddGroup L
  obtain ⟨hu,ultra,hc,integral⟩ := local_norm p L
  obtain ⟨s,hs,hs0,hst,hts,ha,hi⟩ := Q484.Local.ambientInverse p E C ultra good
  exact E.normalizedLog_of_analytic_coordinates_cover C p (Fact.out : p.Prime).pos hc
    integral good (E.cover_of_number_model p M h U he σ hσ) s hs hs0 hst hts ha hi

variable [IsAlgClosed K]
theorem quotient_of_number_model (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (M : Q484.Spread.Model B.variety A.variety) (h : M.respectsAdd)
    (U : A.variety.left.Opens) (he : pointSupport A.variety (0 : A.points).toMul ∈ U)
    (σ : openSource A.variety U ⟶ E.total) (hσ : σ ≫ E.projection = openArrow A.variety U)
    {g : ℕ} (D : A.parameters (Fin g)) (hd : A.goodParameters D)
    (H : ∀ (n : ℕ) (C : E.parameters (Fin n)), E.goodParameters C →
      ∃ log : E.points →+ (Fin n → L), E.normalizedLog p C log ∧
        ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
          AlgebraicIndependent K (log x)) :
    ∃ log : A.points →+ (Fin g → L), A.normalizedLog p D log ∧
      ∀ x : A.points, A.cyclicDense x → AlgebraicIndependent K (log x) := by
  obtain ⟨n,C,_,_,good,_⟩ := E.adapted_chart D hd
  exact E.chart_quotient p D hd (E.cover_of_number_model p M h U he σ hσ)
    (E.regular_open_subgroup_basis p L C good) H

end
end Q484.Geometry.VectorExtension
