import Q484.PositiveSection.Tensor
import Q484.Projection.ProjectiveChartEquiv
import Q484.Geometry.BasisChange
open CategoryTheory AlgebraicGeometry Filter MvPolynomial
open scoped TensorProduct
namespace Q484.PositiveSection
open Q484.Geometry Q484.Projection.ProjectiveChart

variable {K B I : Type} [Field K] [Algebra K ℂ] [CommRing B] [Algebra K B] [Fintype I]

/-- Holomorphicity tested in analytic parameterizations of an affine complex
variety. Only the germ at zero is used. -/
def regularAnalytic (f : (B →ₐ[K] ℂ) → ℂ) : Prop :=
  ∀ (k : ℕ) (p : (Fin k → ℂ) → B →ₐ[K] ℂ),
    (∀ a, AnalyticAt ℂ (fun z => p z a) 0) →
    AnalyticAt ℂ (fun z => f (p z)) 0

def growth19 (z : I → B) {n : ℕ} (f : (Fin n → ℤ) → (B →ₐ[K] ℂ) → ℂ) : Prop :=
  ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (m : Fin n → ℤ) (M eta : ℝ), 0 ≤ M → 0 < eta →
    (∀ k, ‖(m k : ℂ)‖ ≤ M) → ∀ φ, eta ≤ ‖frame z φ‖ →
      ‖f m φ‖ ≤ Real.exp (C * M * (eta ^ d)⁻¹)

/-- The two estimates in Fan–Wan p.84, (19.3) and the following line,
restricted to the affine chart. The tensor is the restriction divided by
the distinguished homogeneous coordinate to the power M. -/
def section19 (g : ℕ) (z : I → B) {n : ℕ}
    (f : (Fin n → ℤ) → (B →ₐ[K] ℂ) → ℂ) : Prop :=
  ∃ c : ℕ, ∀ᶠ b : ℕ in atTop, ∀ (R : ℕ → ℝ) (M : ℕ → ℕ), Tendsto R atTop atTop →
    Tendsto (fun j => (M j : ℝ) * (R j ^ b)⁻¹) atTop atTop →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
    ∀ (m : Fin n → ℤ) (L : ℝ), 1 ≤ L → (∀ k, ‖(m k : ℂ)‖ ≤ L) →
    let eta := (R j ^ b)⁻¹
    let H := C * (M j : ℝ)^g * Real.exp (C * L * (eta ^ c)⁻¹)
    ∃ s : B ⊗[K] ℂ,
      (∀ φ, ‖chartEval φ s * frame z φ ^ M j‖ ≤ H * (1 + eta⁻¹)) ∧
      ∀ φ, 4 * eta ≤ ‖frame z φ‖ →
        ‖chartEval φ s - f m φ‖ ≤ H * eta⁻¹ * (1/2 : ℝ)^(M j)

/-- External input boundary. Fixed smooth projective abelian variety,
closed embedding, standard homogeneous section with its induced metric,
and its exact affine coordinate ring. -/
def fanWan84 (A : AbelianVariety K) {J : Type} [Fintype J] [DecidableEq J]
    (e : A.variety.left ⟶ space J K) [IsClosedImmersion e] (i : J)
    [Algebra K Γ(A.variety.left, e ⁻¹ᵁ U K i)]
    (q : poly K i →ₐ[K] Γ(A.variety.left, e ⁻¹ᵁ U K i)) : Prop :=
  e ≫ projection J K = A.variety.hom →
  ((affine_U K i).preimage e).isoSpec.inv ≫ (e ⁻¹ᵁ U K i).ι ≫ A.variety.hom =
    Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.variety.left, e ⁻¹ᵁ U K i))) →
  (∀ p, q p = e.app (U K i) (chartEquiv K i p)) →
  Nonempty (Γ(A.variety.left, e ⁻¹ᵁ U K i) →ₐ[K] ℂ) →
  ∀ (n : ℕ) (f : (Fin n → ℤ) → (Γ(A.variety.left, e ⁻¹ᵁ U K i) →ₐ[K] ℂ) → ℂ),
    (∀ m, regularAnalytic (f m)) → growth19 (fun k => q (X k)) f →
      section19 (Module.finrank K (lieSpace A.variety A.origin)) (fun k => q (X k)) f
end Q484.PositiveSection


