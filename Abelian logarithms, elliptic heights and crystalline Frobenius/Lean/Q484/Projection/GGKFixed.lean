import Q484.AddChange.Canonical

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj

namespace Q484.AddChange
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}

/-- Milne, Abelian Varieties (1986), p.114, proof of 7.1(a) and Cor.7.2:
choose a symmetric ample bundle over K, and use compatibility of the
complete linear system with extension of scalars. GGK, Appendix A,
pp.226–227: take its fourth power and one fixed basis. GGK §7.1,
p.221: the absolute logarithmic projective height differs by a bounded
amount from the canonical height, whose square root is a Euclidean
norm on the real vector space of the group modulo torsion. Restriction
to a cyclic group suffices. All extensions use the same geometric height. -/
def GGKComparison (A : AbelianVariety K) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (e : A.variety.left ⟶ space I K),
    IsClosedImmersion e ∧ e ≫ projection I K = A.variety.hom ∧
    ∃ (h : ∀ (F : Type) [Field F] [NumberField F] [Algebra K F], A.pointsOver F → ℝ)
      (C : ℝ), 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      (∀ y : A.pointsOver F, ∃ (V : Type) (_ : NormedAddCommGroup V)
        (_ : NormedSpace ℝ V) (v : V), ∀ n : ℕ, h F (n • y) = ‖n • v‖ ^ 2) ∧
      (∀ P : A.points, h F (A.extend F P) = h K (A.extend K P)) ∧
      ∀ (y : A.pointsOver F) (a : I)
        (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K a),
        |affineHeight (pivotRatios e a y hy) - h F y| ≤ C

theorem ggk_quadratic {G : Type} [AddCommGroup G] {h : G → ℝ}
    (hn : ∀ y : G, ∃ (V : Type) (_ : NormedAddCommGroup V)
      (_ : NormedSpace ℝ V) (v : V), ∀ n : ℕ, h (n • y) = ‖n • v‖ ^ 2) :
    (∀ y, 0 ≤ h y) ∧ (∀ (n : ℕ) y, h (n • y) = (n : ℝ)^2 * h y) := by
  constructor
  · intro y
    obtain ⟨V, inst, spaceV, v, hv⟩ := hn y
    have he : h y = ‖v‖ ^ 2 := by simpa using hv 1
    rw [he]
    exact sq_nonneg _
  · intro n y
    obtain ⟨V, inst, spaceV, v, hv⟩ := hn y
    have he : h y = ‖v‖ ^ 2 := by simpa using hv 1
    rw [hv n, he, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg n), mul_pow]

end Q484.AddChange
