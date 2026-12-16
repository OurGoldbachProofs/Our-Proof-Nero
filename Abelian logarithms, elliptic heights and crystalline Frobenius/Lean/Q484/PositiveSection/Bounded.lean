import Q484.PositiveSection.Unit
import Q484.Geometry.BoundedSpec
import Q484.Geometry.SpecFamily
import Q484.Geometry.SectionScalar
open CategoryTheory AlgebraicGeometry MvPolynomial
namespace Q484.PositiveSection
open Q484.Geometry
noncomputable section
variable {K σ B : Type} [Field K] [Algebra K ℂ] [CommRing B] [Algebra K B]
    [Fintype σ] (q : MvPolynomial σ K →ₐ[K] B)

def chartRatios (x : boundedSpec q) (j : σ) := boundedEval q x (q (X j))
def chartScale := unitFactor (chartRatios q)

theorem chartScale_continuous : Continuous (chartScale q) :=
  unitFactor_continuous _ (fun i => boundedEval_continuous q (q (X i)))

def chartH (i : Option σ) (x : boundedSpec q) :=
  chartScale q x * Option.elim i 1 (chartRatios q x)

theorem chartH_bound (i : Option σ) (x : boundedSpec q) : ‖chartH q i x‖ ≤ 1 := by
  cases i with
  | some i => exact unitFactor_section (chartRatios q) x i
  | none =>
    change ‖unitFactor (chartRatios q) x * 1‖ ≤ 1
    rw [mul_one]
    have he := unitFactor_normalized (chartRatios q) x
    have h : 0 ≤ ∑ i, ‖chartRatios q x i * unitFactor (chartRatios q) x‖^2 := by positivity
    nlinarith

def chartEquation (i : Option σ) : Γ((specFamilySource K B).left, ⊤) :=
  (Scheme.ΓSpecIso (.of B)).inv (Option.elim i 1 (fun j => q (X j)))

theorem chartH_eq (i : Option σ) (x : boundedSpec q) :
    chartH q i x = chartScale q x * sectionScalar (specFamilySource K B) ℂ
      (chartEquation q i) (specFamily (boundedEval q x)) := by
  let φ := boundedEval q x
  let b := Option.elim i (1 : B) (fun j => q (X j))
  have he : (specFamily φ).left.appTop ((Scheme.ΓSpecIso (.of B)).inv b) =
      (Scheme.ΓSpecIso (.of ℂ)).inv (φ b) :=
    ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom)).symm b
  have hs : sectionScalar (specFamilySource K B) ℂ (chartEquation q i) (specFamily φ) = φ b := by
    change (Scheme.ΓSpecIso (.of ℂ)).hom ((specFamily φ).left.appTop
      ((Scheme.ΓSpecIso (.of B)).inv b)) = φ b
    rw [he]
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of ℂ)).inv_hom_id (φ b)
  rw [hs]
  cases i <;> simp [chartH, chartRatios, b, φ, Option.elim]
end
end Q484.PositiveSection
