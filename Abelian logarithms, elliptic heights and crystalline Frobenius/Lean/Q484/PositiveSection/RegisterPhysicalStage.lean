import Q484.Main.RegisterBoxStage
import Q484.PositiveSection.RegisterPhysicalStageOf
import Q484.PositiveSection.RegisterPhysicalWords
import Q484.PositiveSection.RegisterPhysicalData
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.PositiveSection
open Q484.Main Q484.Compression Q484.Corners
open Q484.Readout Q484.Scales Topology
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] VectorExtension.ambientTopology
set_option maxRecDepth 4096

open Q484.Upper Q484.Division
variable {K Ω L : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (eₚ : (Fin n → L) → E.ambientPoints L) (v : Fin n → L)
    {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
    (C : RegularChart E.total base ρ) (B : ℝ)
    {k : ℕ} {m : ℕ → ℕ} {D : ℕ → IntermediateField K Ω}
    {Q : ∀ r, fieldRows E.total (D r)}
    {label : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (D r)}


open Q484.MovingCompare IsDedekindDomain
open scoped Fin.CommRing


open Q484.FourierCut Q484.Tubes Q484.Stopping
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 80000
set_option Elab.async false

theorem registerPhysicalStage (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ) (α : ℝ)
    (hscale : PaperScale m aux) (hk : 2 ≤ k)
    (boxes : registerBoxData (k := k) (m := m) (D := D) (Q := Q) (label := label) E R₀ params good period mark aux α) :
    registerPhysicalData (k := k) (m := m) (D := D) (Q := Q) (label := label) E R₀ params good period mark aux α :=
  registerPhysicalStageOf E R₀ params good period mark aux α hscale hk
    (fun d₀ g cc hd => registerPhysicalWords hscale (show 0 < k by omega) d₀ g cc n hd) boxes

end Q484.PositiveSection
#print axioms Q484.PositiveSection.registerPhysicalStage
