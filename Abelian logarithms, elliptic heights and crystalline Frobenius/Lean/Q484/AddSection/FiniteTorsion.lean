import Q484.AddSection.Multiple
import Q484.AddBounds.VectorPower
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.AddSection
open Q484.Geometry Q484.Main Q484.AddBounds Q484.Projection.ProjectiveChart
noncomputable section
set_option maxHeartbeats 1600000

variable {K I L : Type} [Field K] [NormedField L] [Algebra K L] [Fintype I]
    {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs0 : ∀ i (u : fieldSource K ⟶ standardObject A e i), u ≫ standardMap A e i = 1 → u ≫ s i = 1)

open NumberField Filter

include hs0 in
theorem chart_unit_torsion [IsUltrametricDist L] {C : ℝ} (hc : 0 ≤ C)
    (h : standardErrorBound E e s L C) (Y : E.ambientPoints L)
    (c : MaxChart e (E.project _ Y)) (n : ℕ) (hx : n • Y = 0)
    (hn : ‖(n : L)‖ = 1) : ‖chartVector E e s Y c‖ ≤ C := by
  have hbound := chart_torsion E e s hs0 hc h Y c n hx
  rwa [← Nat.cast_smul_eq_nsmul L, norm_smul, hn, one_mul] at hbound

include hs0 in
theorem chart_padic_torsion [IsUltrametricDist L] (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] L] {C : ℝ} (hc : 0 ≤ C)
    (h : standardErrorBound E e s L C) (Y : E.ambientPoints L)
    (c : MaxChart e (E.project _ Y)) (n : ℕ) (hx : n • Y = 0)
    (hn : ¬ p ∣ n) : ‖chartVector E e s Y c‖ ≤ C := by
  apply chart_unit_torsion E e s hs0 hc h Y c n hx
  rw [← map_natCast (algebraMap ℚ_[p] L), norm_algebraMap']
  exact Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn)

theorem finiteTorsion [NumberField K]
    (he : e ≫ projection I K = A.variety.hom)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (hz : ∀ i (u : fieldSource K ⟶ standardObject A e i), u ≫ standardMap A e i = 1 → u ≫ s i = 1) :
    ∃ B : FinitePlace K → ℝ, (∀ v, 1 ≤ B v) ∧ (∀ᶠ v in cofinite, B v = 1) ∧
      ∀ (v : FinitePlace K) (t : ℝ), 0 < t →
      ∀ (F : Type) [NormedField F] [IsUltrametricDist F] [Algebra K F],
        (∀ z : K, ‖algebraMap K F z‖ = (v z)^t) →
        ∀ (Y : E.ambientPoints F) (c : MaxChart e (E.project _ Y)) (n : ℕ),
        n • Y = 0 → ‖n • chartVector E e s Y c‖ ≤ (B v)^t := by
  obtain ⟨B,hB,ha,h⟩ := standard_vector_power E e he s hs
  refine ⟨B,hB,ha,?_⟩
  intro v t ht F _ _ _ hv
  exact chart_torsion E e s hz (Real.rpow_nonneg (zero_le_one.trans (hB v)) _) (h v t ht F hv)
end
end Q484.AddSection
