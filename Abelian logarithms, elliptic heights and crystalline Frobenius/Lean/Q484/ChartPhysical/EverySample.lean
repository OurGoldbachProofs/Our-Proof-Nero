import Q484.ChartPhysical.AppliedGrid
import Q484.ChartPhysical.ShiftsWithBoxes
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.ChartPhysical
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
open Q484.General Q484.Criterion Q484.Tensor Q484.ReceivingFull
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000
set_option linter.unusedVariables false
def EveryAppliedSample (aux : ℕ → ℕ) (α : ℝ) (d₀ : ℕ) (k : ℕ) (seq : ℕ → ℕ) (paper : Bool := false) : Prop :=
    ∀ emb : K →+* ℂ, letI := emb.toAlgebra
    ∀ (ex : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ),
      complexExponential E ex → Function.Surjective ex →
    ∀ (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
      (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
      {Idx : Type} [Fintype Idx] (f : A.variety.left ⟶ space Idx K) (i : Idx),
      f ⁻¹ᵁ U K i ≠ ⊥ → (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U →
      (∀ z : Fin n → ℂ, ex (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) →
      ∀ (a₀ d : ℕ) (B : ℝ), 0 ≤ B →
      ∃ e₁ e₂ : ℕ, 0 < e₁ ∧ ∀ᶠ b : ℕ in atTop, ∀ T : ℝ, 0 ≤ T → ∀ᶠ j in atTop,
        AppliedGrid ex e t C (seq j) (aux j) k α d₀ k a₀ d B e₁ e₂ b T paper ∧
        ∀ z : Fin n → ℤ, 
          let y := fun i => (z i : ℂ)
          let M := shiftBasisMatrix (flattenShift n) e t (t.symm y)
          M.submatrix (sampleIndex n) (sampleIndex n) =
            (periodDiagonal (2 * Real.pi * Complex.I)
              ((2 * (Real.pi : ℂ) * Complex.I) • LinearMap.toMatrix' (e.trans t).symm.toLinearMap) *
              jetMatrix y).transpose
theorem everyAppliedSample (aux : ℕ → ℕ) (α : ℝ) (d₀ : ℕ) (h : PaperScale m aux)
    (hp : 2 ≤ k) (ha : 0 < α) (paper : Bool := false) : EveryAppliedSample (n := n) E C aux α d₀ k m paper := by
  have ready := everyBoxSample (n := n) E C aux α d₀ h hp ha paper
  intro emb
  letI := emb.toAlgebra
  intro ex hex hs e t Idx _ f i hi hC ker a₀ d B hB
  obtain ⟨e₁,e₂,he,run⟩ := ready emb ex hex hs e t f i hi hC ker a₀ d B hB
  refine ⟨e₁,e₂,he,?_⟩
  filter_upwards [run] with b hb
  intro T hT
  filter_upwards [hb T hT, h.m_top.eventually (eventually_ge_atTop 1)] with j hg hm
  exact ⟨appliedGrid ex e t C _ _ _ _ _ _ _ _ _ _ _ _ _ hm paper hg.1 hg.2.1,hg.2.2⟩

theorem shiftsAtEverySample [IsAlgClosed Ω] [IsAlgClosed L] [IsUltrametricDist L]
    (im : K) (him : algebraMap K ℂ im = Complex.I)
    (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ) (hscale : PaperScale m aux)
    (p : ℕ) [Fact p.Prime] (hn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    (rows : receivingRows E eₚ v C.U C.coord B k m D Q label)
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E)
    {Idx : Type} [Fintype Idx] (f : A.variety.left ⟶ space Idx K) (i : Idx)
    [IsClosedImmersion f] (hf : f ≫ projection Idx K = A.variety.hom)
    (hi : f ⁻¹ᵁ U K i ≠ ⊥) (hne : Nonempty (f ⁻¹ᵁ U K i))
    (hC : C.U = E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i))
    (count : powerTorsionSource K Ω) (hggk : GGKComparison (K := K) A)
    (hpos : 0 < n) (hk : 2 ≤ k)
    (hdim : n = 2 * Module.finrank K (lieSpace A.variety A.origin))
    (fw : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (size : ∀ᶠ r in atTop, Module.finrank K (D r) ≤ (m r ^ k)^(n^2+n+1))
    (prime : ∀ᶠ r in atTop, ¬p ∣ m r ^ k) (Z : ℝ) (z : ℕ)
    (disc : ∀ᶠ r in atTop, letI : NumberField (D r) := towerNumberField K (D r)
      (Module.finrank ℚ (D r) : ℝ) + Q484.Division.rootDiscr (D r) ≤ Z*(m r:ℝ)^z)
    {α : ℝ} (hα : 0 < α)
    (model : sampledModelBound C params good R₀)
    (ker : ∀ z : Fin n → ℂ, exp (period z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (point : ∀ᶠ r in atTop, towerPoints K Ω ℂ E.total (towerPoints K (D r) Ω E.total (Q r)) =
      exp (((m r ^ k : ℕ) : ℂ)⁻¹ • mark))
    (labels : ∀ᶠ r in atTop, ∀ x, towerPoints K Ω ℂ E.total
      (towerPoints K (D r) Ω E.total (label r x)) =
      periodValue (exp.comp period.toLinearMap.toAddMonoidHom) (m r ^ k) x)
    (data : ∀ᶠ r in atTop,
        m r ^ k • towerPoints K (D r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) R₀ ∧
        Function.Injective (label r) ∧
        ∀ y : fieldRows E.total (D r), m r ^ k • y = 0 → ∃ x, label r x = y)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (hΔ : SectionDirectionsL (E := E) C params good Δ)
    (height c b₁ : ℕ) (H₀ G₁ radius rad Hw : ℝ) (hr : 0 < rad) (hr1 : rad ≤ 1) (padding : ℝ := 0) (paper : Bool := false) :
    FullCube (k := k) (m := m) (D := D) (Q := Q) (label := label)
      E C im p place R₀ params good period exp mark aux α Δ height c b₁ z Z H₀ G₁ radius rad Hw padding paper ∧
    ∀ d₀ : ℕ, EveryAppliedSample (n := n) E C aux α d₀ k m paper := by
  exact ⟨fullCube E eₚ v C B im him R₀ params good period exp hexp onto mark aux hscale p hn
    place heq rows bost f i hf hi hne hC count hggk hpos hk hdim fw size prime Z z disc hα
    model ker point labels data Δ hΔ height c b₁ H₀ G₁ radius rad Hw hr hr1 padding paper,
    fun d₀ => everyAppliedSample E C aux α d₀ hscale hk hα paper⟩

#print axioms shiftsAtEverySample
end Q484.ChartPhysical
