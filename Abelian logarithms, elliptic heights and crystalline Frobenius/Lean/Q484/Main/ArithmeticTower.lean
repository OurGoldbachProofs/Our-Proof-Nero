import Q484.Main.MarkedTowerBound
import Q484.Main.RegisteredTower
import Q484.Local.RegisterBoxStageBits
import Q484.Criterion.TowerPolynomialRegisters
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
open Q484.Compression

def arithmeticTower (E : VectorExtension A) (R : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (basis : Module.Basis (Fin n) ℤ exp.ker)
    (f : MvPolynomial (Fin n) ℚ) (p : ℕ) [Fact p.Prime]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (eₚ : (Fin n → M) → E.ambientPoints M) (vₚ : Fin n → M)
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J] (C : RegularChart E.total base J) (H : ℝ) : Prop :=
    let V := lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)
    let t := baseCoordinates ℂ params good
    let τ := (2 : ℂ) * Real.pi * Complex.I
    let power := max 2 f.totalDegree
    let k := Fintype.card (Fin n) * power
    let d := Fintype.card (Fin k → Letter (Fin n))
    let b := 100 * d * k
    ∃ (i : K) (S : Finset ℕ) (e : ((Fin n) → ℂ) ≃ₗ[ℂ] V) (u : V)
      (a : (Fin n) → ℤ) (c : (Fin k → Letter (Fin n)) → ℚ) (j q : ℕ → ℕ),
      let U := scaledPeriod e t τ
      let v := t u
      i^2 = -1 ∧ algebraMap K ℂ i = Complex.I ∧ (∀ l ∈ S, Nat.Prime l) ∧
      2 ≤ k ∧ 0 < b ∧ τ ≠ 0 ∧
      (∀ z : (Fin n) → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ n : ℤ, z i = n) ∧
      exp u = towerPoints K Ω ℂ E.total (restrictPoints E.total (fieldPointArrow K Ω) R) ∧
      IsUnit U.det ∧ (∀ i, e (Pi.single i 1) = (basis i : V)) ∧
      periodComparison (periodMatrix e t) v (τ, -(U *ᵥ v), U) =
        (τ, 0, τ • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
      aeval (fun i => (a i : ℂ)) f ≠ 0 ∧
      (∀ x, continuousRationalFunctional ℂ c (sample k τ U x) = U.det ^ power * aeval x f) ∧
      Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => degree b r (j r)) atTop atTop ∧
      (∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r)) ∧
    let emb := towerPoints K Ω ℂ E.total
    let F := fun r => stageSystem k τ U v d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
    let m := fun r => sampledIndex (F r) (P r) (q r)
    let N := fun r => m r ^ k
    ∃ (L : ℕ → IntermediateField K Ω)
      (_fin : ∀ r, FiniteDimensional K (L r)) (_norm : ∀ r, Normal K (L r))
      (_enum : ∀ r, Fintype (L r ≃ₐ[K] L r)),
      letI : ∀ r, FiniteDimensional K (L r) := _fin
      letI : ∀ r, Normal K (L r) := _norm
      letI : ∀ r, Fintype (L r ≃ₐ[K] L r) := _enum
      (∀ r, towerEmbedding (L r) (algebraMap K (L r) i) = Complex.I) ∧
      (∀ᶠ r in atTop, ∀ z : Ω, z ^ N r = 1 → z ∈ L r) ∧
      (∀ᶠ r in atTop, Module.finrank K (L r) ≤
        N r ^ (Fintype.card (Fin n) ^ 2 + Fintype.card (Fin n) + 1)) ∧
      (∀ᶠ r in atTop, ∃ Q : fieldRows E.total Ω,
        N r • Q = restrictPoints E.total (fieldPointArrow K Ω) R ∧
        L r = Q484.Division.levelField (N r) Q ∧
        (L r).fixingSubgroup = Q484.Division.divStabilizer K Ω (N r) Q) ∧
      (∀ᶠ r in atTop, letI : NumberField (L r) := towerNumberField K (L r)
        Q484.Division.unramifiedOutside K (L r) (S ∪ (N r).primeFactors) ∧
        (Module.finrank ℚ (L r) : ℝ) + Q484.Division.rootDiscr (L r) ≤
          Q484.Division.divisionBoundConstant K S * (m r : ℝ) ^
            (k * (Fintype.card (Fin n) ^ 2 + Fintype.card (Fin n) + 1 + 1))) ∧
      ∃ (Q : ∀ r, fieldRows E.total (L r))
        (label : ∀ r, ((Fin n) → ZMod (N r)) →+ fieldRows E.total (L r)),
      (∀ᶠ r in atTop, emb (towerPoints K (L r) Ω E.total (Q r)) = exp ((N r : ℂ)⁻¹ • u)) ∧
      (∀ᶠ r in atTop, ∀ y, emb (towerPoints K (L r) Ω E.total (label r y)) =
        periodValue (exp.comp e.toLinearMap.toAddMonoidHom) (N r) y) ∧
      (∀ᶠ r in atTop,
        N r • towerPoints K (L r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) R ∧
        Function.Injective (label r) ∧
        ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ y, label r y = t) ∧
      receivingRows E eₚ vₚ C.U C.coord H k m L Q label ∧
      PaperScale m (fun r => degree b r (j r)) ∧
      towerSamplingBound (k := k) (m := m) (D := L) (Q := Q) (label := label)
        E eₚ vₚ C H R params good e exp u (fun r => degree b r (j r)) ∧
      registerBoxBits (k := k) (m := m) (D := L) (Q := Q) (label := label)
        E C i p place R params good e u (fun r => degree b r (j r)) (1/(b:ℝ)) ∧
        (∀ᶠ r in atTop, ∀ z ∈ equationSpace ℂ (F r), ∀ x : (Fin n) → ℂ,
          tensorShear k x z ∈ equationSpace ℂ (F r)) ∧
    ∀ D : ℕ,
    ∃ e : ℕ, ∀ᶠ r in atTop,
      let V := equationSpace ℚ (F r) ⊓ LinearMap.ker (rationalFunctional ℚ c)
      let m := m r
      let N := m ^ k
      let bits := Scales.count b r (j r)
      let b := degree b r (j r)
      0 < N ∧ ¬p ∣ m ∧ finrank ℚ V + 1 = finrank ℤ (integralSolutions (F r)) ∧
      ∀ [NeZero N], ∃ S : AddSubgroup (TensorWord (Fin n) k → ZMod N),
        S.index = m ∧ (∀ [Fintype S], sampledBounds (sample k τ U v) m k N S) ∧
    ∃ w : ℕ, 0 < w ∧ w ≤ Fintype.card (TensorWord (Fin n) k) ∧ w = finrank ℚ V ∧
      ∃ A : Matrix (TensorWord (Fin n) k) (Fin w) ℤ, ∃ R : Matrix (Fin w) (TensorWord (Fin n) k) ℤ,
      (∀ i j, |A i j| ≤ (2:ℤ)^bits) ∧ R * A = 1 ∧
      Function.LeftInverse (ColumnMap N R) (ColumnMap N A) ∧
      (∀ L : ℕ, L ≤ m^D → ∀ i : Option ((Fin n) → Fin L), ∃ z : Fin w → ℂ,
        ‖gridJet k τ U f a i - (fun g => ∑ j, (A g j : ℂ) * z j)‖ ≤ ((2:ℝ)^(m^4))⁻¹ ∧
        ∀ j, ‖z j‖ ≤ (m:ℝ)^e) ∧
      ∀ g : CoordinateAut (TensorWord (Fin n) k) N,
        let Y := S.map g.toAddEquiv.toAddMonoidHom
        let col := ColumnMap N A
        let T := (Y ⊓ col.range).comap Y.subtype
        let idx := (Y ⊔ col.range).index
        Y.index = m ∧ FrequencyBudget Y col.range b ∧ b ≤ idx ∧
        m * Nat.card (Y.comap col) = idx * N ^ Fintype.card (Fin w) ∧
        Nat.card (Y ⧸ T) * (idx * N ^ w) = N ^ Fintype.card (TensorWord (Fin n) k) ∧
        ∃ E : S ≃ (Y ⧸ T) × (Y.comap col), ∀ x : S,
          ColumnMap N R (g x.val) = ColumnMap N R (cosetRep T (E x).1).val + (E x).2.val

open Q484.MovingCompare Q484.Smooth Q484.FourierCut Q484.Tubes
open IsDedekindDomain
include ac nf in
theorem arithmetic_tower [IsAlgClosed M] [IsUltrametricDist M]
    (E : VectorExtension A) (R : E.points)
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
    (fw : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (data : registeredTower (Ω := Ω) E R params good exp basis f p eₚ vₚ C H) :
    arithmeticTower (Ω := Ω) E R params good exp basis f p place eₚ vₚ C H := by
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  unfold arithmeticTower
  intro V t τ power k d b
  obtain ⟨i,S,e,u,a,c,j,q,hi,hiC,hS,hk,hb,hτ,ker,hu,hU,he,hcmp,ha,read,hN,hD,h,
    L,hfin,hnorm,enum,hiL,roots,size,hfield,grow,Q,label,B,hB,hQ,hl,hdata,rows,scales,sampling,_,stable,tests⟩ := data
  letI : ∀ r, FiniteDimensional K (L r) := hfin
  letI : ∀ r, Normal K (L r) := hnorm
  letI : ∀ r, Fintype (L r ≃ₐ[K] L r) := enum
  have prime := (selected_bounds h).mono fun r hr =>
    (mt ((Fact.out : p.Prime).dvd_of_dvd_pow (n := k)) hr.2)
  have disc := grow.mono fun r hr => hr.2
  let Z := Q484.Division.divisionBoundConstant K S
  let z := k * (Fintype.card (Fin n) ^ 2 + Fintype.card (Fin n) + 1 + 1)
  have boxes := register_box_stage_bits E eₚ vₚ C H i hiC R params good e exp hexp onto u
    (fun r => degree b r (j r)) scales p hn place heq rows bost F i₀ hf hi₀ hne hC
    count hggk hpos hk hdim fw (by simpa only [Fintype.card_fin] using size) prime
    Z z disc (by positivity : 0 < 1/(b:ℝ)) roots sampling
  refine ⟨i,S,e,u,a,c,j,q,hi,hiC,hS,hk,hb,hτ,ker,hu,hU,he,hcmp,ha,read,hN,hD,h,
    L,hfin,hnorm,enum,hiL,roots,size,hfield,grow,Q,label,hQ,hl,hdata,rows,scales,sampling,boxes,stable,?_⟩
  intro D
  obtain ⟨hscl,hbits,hs⟩ := tests D
  exact towerPolynomialRegisters _ c _ _ _ hτ hscl hbits hs

end Q484.Main
