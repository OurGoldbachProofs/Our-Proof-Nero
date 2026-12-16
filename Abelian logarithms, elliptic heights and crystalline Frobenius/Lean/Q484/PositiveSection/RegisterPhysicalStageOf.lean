import Q484.Main.RegisterBoxStage
import Q484.PositiveSection.RegisterPhysical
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

theorem registerPhysicalStageOf (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ) (α : ℝ)
    (hscale : PaperScale m aux) (hk : 2 ≤ k)
    (hwords : ∀ (d₀ g cc : ℕ), k+180 ≤ d₀+2+(62*(g+1)+4)+130 →
      ∀ᶠ i in atTop, RegisterPhysicalWords (m i) k d₀ g cc n)
    (boxes : registerBoxData (k := k) (m := m) (D := D) (Q := Q) (label := label) E R₀ params good period mark aux α) :
    registerPhysicalData (k := k) (m := m) (D := D) (Q := Q) (label := label) E R₀ params good period mark aux α := by
  unfold registerPhysicalData
  intro t g l h
  obtain ⟨D₁,B₁,hB,hDM,hM,hD⟩ := registerPhysicalConstants period t mark
  obtain ⟨cc,d₀,hd,run⟩ := boxes
  refine ⟨D₁,hDM,cc,d₀,hd,?_⟩
  have hl : 0 < l := Fintype.card_pos
  filter_upwards [run] with b₀ hb₀
  intro T hT s C₀ hC₀
  filter_upwards [hb₀ T hT C₀ hC₀, hwords d₀ g cc (by omega),
    eventually_physicalInput hscale hk hl hd hB,
    hscale.m_top.eventually (registerPhysicalBound l (show 4 < d₀ by omega) hB),
    (smooth_top.comp hscale.m_top).eventually (eventually_ge_atTop 1),
    hscale.m_top.eventually (eventually_ge_atTop 1)] with j dat hword hp hbound hR hm
  intro R N P Wmax side β
  obtain ⟨hN,dat⟩ := dat
  refine ⟨hN,?_⟩
  intro nz ne
  letI : NumberField (D j) := towerNumberField K (D j)
  obtain ⟨bad,hbad,hQ,hinj,ho,hfix,ζ,hζ,hτ,letters⟩ := dat
  refine ⟨bad,hbad,hQ,hinj,ho,hfix,?_⟩
  intro τ ψ
  refine ⟨ζ,hζ,hτ,?_⟩
  intro I r m₁ idx coord active S hm₁
  let slot := fun a => activeEmbedding idx (targetGridKey (targetWord k h) coord (active a))
  obtain ⟨raw,hboxes,hphys,U₀,hU,hw⟩ := letters idx slot
  have hJ : 0 < m j * ⌈R⌉₊^(k+65) :=
    Nat.mul_pos hm (pow_pos (Nat.ceil_pos.mpr (zero_lt_one.trans_le hR)) _)
  exact registerPhysical (m₀ := m j) (k := k) (label j) hinj ho (Q j) hfix period t mark
    (fun _ => D₁) (fun _ => hDM) hM (fun _ => hD) hword hp hbound idx coord active S τ ζ side P Wmax ψ
    hζ.pow_eq_one hτ hm₁ hR bad.card hbad hJ raw U₀ (hboxes S) hphys hU hw

end Q484.PositiveSection
#print axioms Q484.PositiveSection.registerPhysicalStageOf
