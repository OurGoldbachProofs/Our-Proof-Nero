import Q484.Projection.GGKComparison
import Q484.Projection.Embedding

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj

namespace Q484.AddChange
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}

/-- Silverman, AWS 2024, Theorems 4.8 and 5.2(a-c), applied to one
symmetric very ample bundle over K (Milne, Abelian Varieties, Cor. 7.2).
Restrict the same geometric canonical height to each finite extension.
No norm, positivity, or uniform comparison across embeddings is required. -/
def SymmetricHeight (A : AbelianVariety K) : Prop :=
  ∃ (n : ℕ) (e : A.variety.left ⟶ space (Fin n) K),
    IsClosedImmersion e ∧ e ≫ projection (Fin n) K = A.variety.hom ∧
    ∃ (h : ∀ (F : Type) [Field F] [NumberField F] [Algebra K F], A.pointsOver F → ℝ)
      (C : ℝ), ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      (∀ (n : ℕ) y, h F (n • y) = (n : ℝ)^2 * h F y) ∧
      (∀ P : A.points, h F (A.extend F P) = h K (A.extend K P)) ∧
      ∀ (y : A.pointsOver F) (a : Fin n)
        (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K a),
        |affineHeight (pivotRatios e a y hy) - h F y| ≤ C

private theorem projective_nonneg {F I : Type} [Field F] [NumberField F]
    [Fintype I] (x : I → F) : 0 ≤ affineHeight x := by
  apply le_trans _ (cost_le_affineHeight x ∅)
  unfold Q484.Local.coefficientCost
  exact add_nonneg (Finset.sum_nonneg fun v _ => div_nonneg (logSize_nonneg x v.1)
    (by positivity)) (Finset.sum_nonneg fun v _ =>
      mul_nonneg (by positivity) (logSize_nonneg x v.1))

private theorem quadratic_nonneg {G : Type} [AddCommGroup G] (h : G → ℝ) (C : ℝ)
    (quad : ∀ (n : ℕ) y, h (n • y) = (n : ℝ)^2 * h y)
    (low : ∀ y, -C ≤ h y) (y : G) : 0 ≤ h y := by
  by_contra! hy
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (C / -h y))
  have hn1 : (1:ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn2 : C / -h y < (n:ℝ)^2 :=
    ((le_max_right _ _).trans_lt hn).trans_le (by nlinarith only [hn1])
  have big := (div_lt_iff₀ (neg_pos.mpr hy)).mp hn2
  have small := low (n • y)
  rw [quad] at small
  linarith only [big, small]

private theorem pivot_exists {F I : Type} [Field F] [Algebra K F]
    (e : A.variety.left ⟶ space I K) (y : A.pointsOver F) :
    ∃ i : I, y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i := by
  have hx : e (y.toMul.left (⊥ : PrimeSpectrum F)) ∈ ⨆ i : I, U K i := by
    rw [Q484.Projection.ProjectiveChart.cover]
    trivial
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨i, hi⟩

theorem SymmetricHeight.projective (source : SymmetricHeight (K := K) A) :
    Q484.Projection.ProjectiveEmbedding A := by
  obtain ⟨n,e,closedE,he,_⟩ := source
  exact ⟨n,e,closedE,he⟩

theorem SymmetricHeight.ggk (source : SymmetricHeight (K := K) A) :
    GGKComparison (K := K) A := by
  obtain ⟨n, e, closedE, he, h, C, hf⟩ := source
  refine ⟨Fin n, inferInstance, e, closedE, he, h, |C|, abs_nonneg _, ?_⟩
  intro F _ _ _
  obtain ⟨quad, base, bound⟩ := hf F
  have low (y : A.pointsOver F) : -C ≤ h F y := by
    obtain ⟨i,hi⟩ := pivot_exists e y
    linarith only [(abs_le.mp (bound y i hi)).2, projective_nonneg (pivotRatios e i y hi)]
  refine ⟨?_, base, fun y i hi => (bound y i hi).trans (le_abs_self C)⟩
  intro y
  refine ⟨ℝ, inferInstance, inferInstance, Real.sqrt (h F y), ?_⟩
  intro n
  rw [quad, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg n), mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (quadratic_nonneg (h F) C quad low y)]

theorem SymmetricHeight.silverman (source : SymmetricHeight (K := K) A) :
    SilvermanHeight (K := K) A :=
  silvermanHeight_of_ggk source.ggk

/-- Alternative use of Silverman, Theorems 4.8 and 5.2, for the sum
of the hyperplane divisor and its pullback by inversion. The two
pivots may be different. This input is not needed by SymmetricHeight.silverman. -/
theorem silvermanHeight_of_inversion_sum
    (source : ∀ {J : Type} [Fintype J] (e : A.variety.left ⟶ space J K)
      [IsClosedImmersion e], e ≫ projection J K = A.variety.hom →
      ∃ (h : ∀ (F : Type) [Field F] [NumberField F] [Algebra K F], A.pointsOver F → ℝ)
        (C : ℝ), ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
        (∀ (n : ℕ) y, h F (n • y) = (n : ℝ)^2 * h F y) ∧
        (∀ P : A.points, h F (A.extend F P) = h K (A.extend K P)) ∧
        ∀ (y : A.pointsOver F) (a b : J)
          (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K a)
          (hz : (-y).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K b),
          |affineHeight (pivotRatios e a y hy) +
            affineHeight (pivotRatios e b (-y) hz) - h F y| ≤ C) :
    SilvermanHeight (K := K) A := by
  intro J _ e _ he
  obtain ⟨h,C,hf⟩ := source e he
  refine ⟨h, |C|, abs_nonneg _, ?_⟩
  intro F _ _ _
  obtain ⟨quad,base,bound⟩ := hf F
  have upper (y : A.pointsOver F) (a : J)
      (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K a) :
      affineHeight (pivotRatios e a y hy) ≤ h F y + |C| := by
    obtain ⟨b,hz⟩ := pivot_exists e (-y)
    linarith only [(abs_le.mp (bound y a b hy hz)).2,
      projective_nonneg (pivotRatios e b (-y) hz), le_abs_self C]
  refine ⟨quadratic_nonneg (h F) |C| quad ?_, quad, base, upper⟩
  intro y
  obtain ⟨a,hy⟩ := pivot_exists e y
  linarith only [upper y a hy, projective_nonneg (pivotRatios e a y hy)]

end Q484.AddChange
#print axioms Q484.AddChange.silvermanHeight_of_inversion_sum
#print axioms Q484.AddChange.SymmetricHeight.projective
#print axioms Q484.AddChange.SymmetricHeight.ggk
#print axioms Q484.AddChange.SymmetricHeight.silverman
