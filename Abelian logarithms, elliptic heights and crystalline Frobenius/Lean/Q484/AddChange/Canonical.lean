import Q484.AddChange.Pivot
import Q484.AddChange.Cost

open NumberField Filter Q484.Main
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
variable {K I D : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (i : I) (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i) ≤ V)

variable [Fintype I] [NumberField K] [Finite D] (f : D → Γ(E.total.left,V))

/-- Silverman, Canonical Heights on Abelian Varieties (AWS 2024), §4,
Definitions 4.4–5, Proposition 4.6, Theorem 4.8(b,c), Remark 4.10,
and Theorem 5.2(a–c). Use the hyperplane divisor plus its pullback by
negation. The absolute height of the normalized tuple is at most the
height of this symmetric divisor up to a bounded function. -/
def SilvermanHeight (A : AbelianVariety K) : Prop :=
  ∀ {J : Type} [Fintype J] (g : A.variety.left ⟶ space J K) [IsClosedImmersion g],
    g ≫ projection J K = A.variety.hom →
    ∃ (h : ∀ (F : Type) [Field F] [NumberField F] [Algebra K F], A.pointsOver F → ℝ)
      (C : ℝ), 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      (∀ y, 0 ≤ h F y) ∧
      (∀ (n : ℕ) y, h F (n • y) = (n : ℝ)^2 * h F y) ∧
      (∀ P : A.points, h F (A.extend F P) = h K (A.extend K P)) ∧
      ∀ (y : A.pointsOver F) (a : J)
        (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ g ⁻¹ᵁ U K a),
        affineHeight (pivotRatios g a y hy) ≤ h F y + C

include he in
theorem bounded_projection (R : E.points) (hsil : SilvermanHeight (K := K) A) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      (Y : E.ambientPoints F) (n j : ℕ), 0 < n → j ≤ n →
      n • Y = j • restrictPoints E.total (fieldPointArrow K F) R →
      ∀ (hy : (E.project _ Y).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i),
      affineHeight (pivotRatios e i (E.project _ Y) hy) ≤ H := by
  obtain ⟨h,C,hC,hprop⟩ := hsil e he
  let P : A.points := E.project _ R
  have hp := (hprop K).1 (A.extend K P)
  refine ⟨h K (A.extend K P) + C,add_nonneg hp hC,?_⟩
  intro F _ _ _ Y n j hn hj heq hy
  obtain ⟨_,hm,hbase,hcomp⟩ := hprop F
  have hrel : n • E.project _ Y = j • A.extend F P := by
    rw [← map_nsmul,heq,map_nsmul]
    congr 1
  refine (hcomp _ i hy).trans (add_le_add ?_ le_rfl)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)^2)
  rw [← hm, hrel, hm, hbase]
  exact mul_le_mul_of_nonneg_right (by gcongr) hp

end Q484.AddChange

