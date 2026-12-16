import Q484.Main.JetArithmeticExclusion
import Q484.Main.ArithmeticJetDisk
namespace Q484.Main
open Q484.Division Q484.Upper Q484.General Q484.Quant Q484.Scales Filter
open Q484.Local Q484.Tensor Q484.Main Q484.Stopping
open scoped Classical NumberField
open Q484.Compression IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

set_option maxRecDepth 12000
set_option Elab.async false
set_option exponentiation.threshold 1100
set_option linter.unusedVariables false

open Q484.PositiveSection

open Q484.FourierCut Q484.Corners Q484.Arch Q484.MovingCompare
open scoped Fin.CommRing
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
open Q484.FourierCut Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase Q484.Scales
open Q484.NodeVary Q484.ReceivingFull
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 50000
open Q484.Projection Q484.AddChange Q484.Spread
set_option maxHeartbeats 3800000

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K}
    {n : ℕ} [Nonempty (Fin n)]
    {M : Type} [NontriviallyNormedField M] [CharZero M] [Algebra K M]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology

include ac nf in
theorem no_arithmetic_towers (E : VectorExtension A)
    (params : E.parameters (Fin n)) (good : chartGood params)
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (basis : Module.Basis (Fin n) ℤ exp.ker)
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (eₚ : (Fin n → M) → E.ambientPoints M) (l : E.points →+ (Fin n → M))
    [NormedAlgebra ℚ_[p] M] [CompleteSpace M] [IsAlgClosed M]
    (hc : E.goodParameters params)
    (he : ContinuousAt eₚ 0) (he0 : eₚ 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin n → M) × (Fin n → M)), eₚ (z.1 + z.2) = eₚ z.1 + eₚ z.2)
    (hd : HasFDerivAt (E.ambientCoord params ∘ eₚ) (ContinuousLinearMap.id M (Fin n → M)) 0)
    (han : AnalyticAt M (E.ambientCoord params ∘ eₚ) 0)
    [IsUltrametricDist M] (hexp : complexExponential E exp)
    (onto : Function.Surjective exp) (hlog : E.normalizedLog p params l)
    (hn : ‖(p : M)‖ = (p : ℝ)⁻¹)
    (heq : place = markedPlace (algebraMap K M))
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E)
    (count : letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K; powerTorsionSource K Ω)
    (hggk : GGKComparison (K := K) A)
    (hpos : 0 < n) (hdim : n = 2 * Module.finrank K (lieSpace A.variety A.origin))
    (fw : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (hsil : SilvermanHeight (K := K) A)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (T : ImageTarget) (hT : T.ordinary) (embedding : ℝ × ℝ → T.Y)
    (iso : ∀ x y, T.dist (embedding x) (embedding y) = cartesianLength x y)
    (data : arithmeticTowers (Ω := Ω) E params good exp basis p place eₚ l) : False := by
  obtain ⟨Z,J,hJ,Y,H,hH,hU,gen,d,F,closed,hF,hi,hne,hZ,δ,hδ,hd1,add,select⟩ :=
    arithmetic_jet_disk E params good exp basis p place eₚ l hc he he0 ha hd han hexp data
  obtain ⟨R,f,_,_,vanish,_,small,_,_,r,hx,_,tower,ctrl⟩ := select Set.univ Filter.univ_mem
  have hv : ‖l R‖ < δ / 2 := by
    simpa only [one_smul] using (small 1 (by simp)).2
  exact jet_arithmetic_exclusion E R params good exp hexp onto basis f p eₚ l hlog
    (receivingRegular E Z Y hx) H hn place heq bost F none hF hi hne hZ count hggk hpos hdim
    fw hsil hU (receivingRegular_gen E Z Y hx gen) hH δ hδ hd1 he0 add ctrl hv
    targets ord ext flux T hT embedding iso tower vanish

end Q484.Main
#print axioms Q484.Main.no_arithmetic_towers
