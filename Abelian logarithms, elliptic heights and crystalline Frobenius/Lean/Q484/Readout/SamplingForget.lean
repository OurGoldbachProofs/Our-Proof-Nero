import Q484.Main.SamplingDataBound
import Q484.Main.SamplingData
import Q484.Main.NamedChart
import Q484.Readout.RealLetter
import Q484.Readout.LetterRadius
import Q484.Readout.LetterCutoff
import Q484.Scales.Paper
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Main
open Q484.Readout Q484.Scales Topology
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] VectorExtension.ambientTopology
set_option maxRecDepth 4096


theorem levelSamplingBound.forget {K L Ω : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field L]
    [NumberField L] [Field Ω] [Algebra K L] [Algebra K Ω] [Algebra L Ω]
    [IsScalarTower K L Ω] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {ρ : Type} [Fintype ρ] {x₀ : fieldSource K ⟶ E.total}
    {C : RegularChart E.total x₀ ρ} {params : E.parameters (Fin n)} {good : chartGood params}
    {period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)}
    {mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)}
    {D₀ d : ℕ} {P Q₀ : ℝ} {u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin n → ℂ)}
    {H : ℝ} {a b₀ m₀ : ℕ} {M₁ : ℝ} {c a₂ a₁ : ℕ} {C₀ C₁ C₂ : ℝ} {M : ℕ}
    {eta W r : ℝ} {Q : fieldRows E.total L} {label : (Fin n → ZMod N) →+ fieldRows E.total L}
    {hi : Function.Injective label} {ho : ∀ y, N • y = 0 → ∃ v, label v = y}
    {hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q}
    {bad : Finset (FullGrid (Fin n) N)}
    (h : levelSamplingBound (Ω := Ω) C params good period mark D₀ d P Q₀ u H a b₀ m₀ M₁ c a₂ a₁
      C₀ C₁ C₂ M eta W r Q label hi ho hf bad) :
    levelSampling (Ω := Ω) C params good period mark D₀ d P Q₀ u H a b₀ m₀ M₁ c a₂ a₁
      C₀ C₁ C₂ M eta W r Q label hi ho hf bad := by
  unfold levelSampling
  intro t g l i e
  obtain ⟨I,weight,hI,hcost,hmax,hpos,hbudget,harch,z,hdir,hz,h0,ht,hletter⟩ := h i e
  refine ⟨I,weight,hI,hcost,hmax,hpos,hbudget,harch,z,hdir,hz,h0,ht,?_⟩
  intro τ J Y _ _ imag himag forms m a₀ δ hper hmark L₀ hL hm bits err S hS herr idx p
    A₀ D B₀ T mass B H₀ b hmass hsize hbudget'
  obtain ⟨U,hu,hrest⟩ := hletter J imag himag forms m a₀ δ hper hmark L₀ hL hm bits S hS herr
    idx p hmass hsize hbudget'
  exact ⟨U,hu.forget,hrest⟩

end Q484.Main

