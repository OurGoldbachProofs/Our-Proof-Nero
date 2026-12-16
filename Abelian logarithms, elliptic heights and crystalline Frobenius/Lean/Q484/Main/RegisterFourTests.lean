import Q484.Main.RegisteredTower
import Q484.Main.RegisterStability
import Q484.Main.RegisterSelected
import Q484.PositiveSection.RegisterPhysicalStage
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical TensorProduct NumberField Fin.CommRing
open MvPolynomial Matrix Module Asymptotics Q484.Criterion
namespace Q484.Main
open Q484.Arch Q484.TangentBase Q484.Spread Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Q484.Upper

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K}
    {n : ℕ} [Nonempty (Fin n)]
    {M : Type} [NontriviallyNormedField M] [CharZero M] [Algebra K M]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]

set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open Topology Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange
attribute [local instance] sectionAlgebra

open Q484.PositiveSection Q484.Local Q484.Division
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

open Q484.MovingCompare Q484.Smooth Q484.FourierCut Q484.Tubes
open IsDedekindDomain
include ac nf in
theorem registered_tower [IsAlgClosed M] [IsUltrametricDist M]
    (E : VectorExtension A) (R : E.points)
    (hdense : DenseRange (fun r : ℤ =>
      pointSupport A.variety (r • E.project (fieldSource K) R).toMul))
    (cd : CD17 A (E.project (fieldSource K) R) Ω)
    (params : E.parameters (Fin n)) (good : chartGood params)
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (basis : Module.Basis (Fin n) ℤ exp.ker)
    (f : MvPolynomial (Fin n) ℚ) (p : ℕ) [Fact p.Prime]
    (eₚ : (Fin n → M) → E.ambientPoints M) (vₚ : Fin n → M)
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J] (C : RegularChart E.total base J) (H : ℝ)
    (hn : ‖(p : M)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K M))
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E)
    {Idx : Type} [Fintype Idx] (F : A.variety.left ⟶ space Idx K) (i₀ : Idx)
    [IsClosedImmersion F] (hf : F ≫ projection Idx K = A.variety.hom)
    (hi₀ : F ⁻¹ᵁ U K i₀ ≠ ⊥) (hne : Nonempty (F ⁻¹ᵁ U K i₀))
    (hC : C.U = E.projection.left ⁻¹ᵁ (F ⁻¹ᵁ U K i₀))
    (count : letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K; powerTorsionSource K Ω)
    (hggk : GGKComparison (K := K) A)
    (hpos : 0 < n) (hdim : n = 2 * Module.finrank K (lieSpace A.variety A.origin))
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    (fw : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (data : selectedTowerBound (Ω := Ω) E R params good exp basis f p eₚ vₚ C H) :
    registeredTower (Ω := Ω) E R params good exp basis f p eₚ vₚ C H := by
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  unfold registeredTower
  intro V t τ power k d b
  obtain ⟨i,S,e,u,a,c,j,q,hi,hiC,hS,hk,hb,hτ,ker,hu,hU,he,hcmp,ha,read,hN,hD,h,
    L,hfin,hnorm,enum,hiL,roots,size,hfield,grow,Q,label,B,hB,hQ,hl,hdata,rows,scales,sampling,_⟩ := data
  letI : ∀ r, FiniteDimensional K (L r) := hfin
  letI : ∀ r, Normal K (L r) := hnorm
  letI : ∀ r, Fintype (L r ≃ₐ[K] L r) := enum
  have prime := (selected_bounds h).mono fun r hr =>
    (mt ((Fact.out : p.Prime).dvd_of_dvd_pow (n := k)) hr.2)
  have disc := grow.mono fun r hr => hr.2
  let Z := Q484.Division.divisionBoundConstant K S
  let z := k * (Fintype.card (Fin n) ^ 2 + Fintype.card (Fin n) + 1 + 1)
  have boxes := register_box_stage E eₚ vₚ C H i hiC R params good e exp hexp onto u
    (fun r => degree b r (j r)) scales p hn place heq rows bost F i₀ hf hi₀ hne hC
    count hggk hpos hk hdim fw (by simpa only [Fintype.card_fin] using size) prime
    Z z disc (by positivity : 0 < 1/(b:ℝ)) roots sampling
  have phys := registerPhysicalStage E R params good e u (fun r => degree b r (j r)) (1/(b:ℝ))
    scales hk boxes
  have prob := register_selected E R params good e u i hiC hk (d := d) rfl le_rfl h
    planes fw L Q Z z label B hB disc phys
  refine ⟨i,S,e,u,a,c,j,q,hi,hiC,hS,hk,hb,hτ,ker,hu,hU,he,hcmp,ha,read,hN,hD,h,
    L,hfin,hnorm,enum,hiL,roots,size,hfield,grow,Q,label,B,hB,hQ,hl,hdata,rows,scales,sampling,boxes,?_⟩
  exact register_four_tests E R hdense cd rfl h hb (fun r => ↥(L r)) Q label B hB hdata prob
    (lt_of_lt_of_le (by decide : 0 < 2) hk) hτ hU.ne_zero f a c _ (pow_ne_zero _ hU.ne_zero) ha read hN

end Q484.Main
