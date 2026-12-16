import Q484.AddChange.Canonical

open NumberField Q484.Main
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}

/-- Silverman, Canonical Heights on Abelian Varieties (AWS 2024),
    Definitions 4.4–5, Proposition 4.6, Theorem 4.8(b,c), Remark 4.10,
    Theorem 5.2(a–c). H is the projective height, W a Weil height for
    the sum of the hyperplane divisor and its pullback by negation, and
    h its canonical height. Both comparison constants are uniform over
    all finite extensions. -/
def SilvermanComparison (A : AbelianVariety K) : Prop :=
  ∀ {J : Type} [Fintype J] (g : A.variety.left ⟶ space J K) [IsClosedImmersion g],
    g ≫ projection J K = A.variety.hom →
    ∃ (H W h : ∀ (F : Type) [Field F] [NumberField F] [Algebra K F], A.pointsOver F → ℝ)
      (C₁ C₂ : ℝ), 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      (∀ y, 0 ≤ H F y) ∧
      (∀ (y : A.pointsOver F) (a : J)
        (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ g ⁻¹ᵁ U K a),
        H F y = affineHeight (pivotRatios g a y hy)) ∧
      (∀ y, |W F y - (H F y + H F (-y))| ≤ C₁) ∧
      (∀ y, |h F y - W F y| ≤ C₂) ∧
      (∀ (n : ℕ) y, h F (n • y) = (n : ℝ)^2 * h F y) ∧
      (∀ P : A.points, h F (A.extend F P) = h K (A.extend K P))

theorem silvermanHeight_of_comparison (hc : SilvermanComparison (K := K) A) :
    SilvermanHeight (K := K) A := by
  intro J _ g _ hg
  obtain ⟨H, W, h, C₁, C₂, h₁, h₂, hF⟩ := hc g hg
  refine ⟨h, C₁ + C₂, add_nonneg h₁ h₂, ?_⟩
  intro F _ _ _
  obtain ⟨hH, hchart, hW, hh, hquad, hbase⟩ := hF F
  have bound (y : A.pointsOver F) : H F y ≤ h F y + (C₁ + C₂) := by
    linarith [(abs_le.mp (hW y)).1, (abs_le.mp (hh y)).1, hH (-y)]
  refine ⟨?_, hquad, hbase, ?_⟩
  · intro y
    by_contra! hneg
    have hp : 0 < -h F y := neg_pos.mpr hneg
    obtain ⟨n, hn⟩ := exists_nat_gt ((C₁ + C₂) / (-h F y) + 1)
    have hlarge : (C₁ + C₂) / (-h F y) < (n : ℝ)^2 := by
      nlinarith [sq_nonneg ((n : ℝ) - 1/2)]
    have hlow := (hH (n • y)).trans (bound (n • y))
    rw [hquad] at hlow
    linarith [(div_lt_iff₀ hp).mp hlarge]
  · intro y a hy
    rw [← hchart y a hy]
    exact bound y

end Q484.AddChange
