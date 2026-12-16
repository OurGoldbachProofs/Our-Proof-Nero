import Q484.Main.SampledSelection
import Q484.Main.ObstructionSampled
import Q484.HeightGrid.OrbitUnramified
import Q484.Main.SelectionBounds
import Q484.Main.ArithmeticSelection

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical TensorProduct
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
def selectedTower (E : VectorExtension A) (R : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (basis : Module.Basis (Fin n) ℤ exp.ker)
    (f : MvPolynomial (Fin n) ℚ) (p : ℕ)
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
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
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
        (label : ∀ r, ((Fin n) → ZMod (N r)) →+ fieldRows E.total (L r))
        (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (TensorWord (Fin n) k → ZMod l.val))
        (hB : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l)),
      (∀ᶠ r in atTop, emb (towerPoints K (L r) Ω E.total (Q r)) = exp ((N r : ℂ)⁻¹ • u)) ∧
      (∀ᶠ r in atTop, ∀ y, emb (towerPoints K (L r) Ω E.total (label r y)) =
        periodValue (exp.comp e.toLinearMap.toAddMonoidHom) (N r) y) ∧
      (∀ᶠ r in atTop,
        N r • towerPoints K (L r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) R ∧
        Function.Injective (label r) ∧
        ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ y, label r y = t) ∧
      receivingRows E eₚ vₚ C.U C.coord H k m L Q label ∧
      PaperScale m (fun r => degree b r (j r)) ∧
      towerSampling (k := k) (m := m) (D := L) (Q := Q) (label := label)
        E eₚ vₚ C H R params good e exp u (fun r => degree b r (j r)) ∧
      ((∀ᶠ r in atTop,
        ∀ [NeZero (N r)] (haux : q r ∣ N r) (hdv : ∀ l : ↥(P r), l.val ∣ N r)
          (hi : Function.Injective (label r))
          (ho : ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ x, label r x = t)
          (hf : ∀ g : L r ≃ₐ[K] L r, g • (N r • Q r) = N r • Q r)
          (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
          letI : NumberField (L r) := towerNumberField K (L r)
          letI : IsGalois K (L r) := towerGalois K (L r)
          Nonempty (NodeOrbitData (fun _ : Fin k => (Sum.inl () : Letter (Fin n))) (P r) haux hdv
            (F r) (B r) (hB r) (globalOrdered (label r) hi ho (Q r) hf k)
            (Q484.Scales.count b r (j r)) (window b r (j r)) z ((degree b r (j r) : ℝ)^(-(1 / (b : ℝ)))))) →
        (∀ᶠ r in atTop, ∀ z ∈ equationSpace ℂ (F r), ∀ x : (Fin n) → ℂ,
          tensorShear k x z ∈ equationSpace ℂ (F r)) ∧
        ∀ D : ℕ,
    PaperScale m (fun r => degree b r (j r)) ∧
    ((fun r => Real.log ((2:ℝ)^Scales.count b r (j r))) =o[atTop]
      (fun r => Real.log (degree b r (j r) : ℝ))) ∧
    ∀ᶠ r in atTop,
      let V := equationSpace ℚ (F r) ⊓ LinearMap.ker (rationalFunctional ℚ c)
      let N := m r ^ k
      0 < finrank ℚ V ∧ finrank ℚ V + 1 = finrank ℤ (integralSolutions (F r)) ∧
      HasJetBasis τ U f a V (Scales.count b r (j r)) (m r) D ∧
      0 < N ∧ ¬p ∣ m r ∧
      ∀ [NeZero N], ∃ S : AddSubgroup (TensorWord (Fin n) k → ZMod N),
        S.index = m r ∧
        (∀ [Fintype S], sampledBounds (sample k τ U v) (m r) k N S) ∧
        ∀ g : CoordinateAut (TensorWord (Fin n) k) N,
          FrequencyBudget (S.map g.toAddEquiv.toAddMonoidHom)
            ((rationalLattice V).toAddSubgroup.map (reduceIntegral N)) (degree b r (j r)))

include ac nf in
/-- Fix the chart and its receiving bound before shrinking the logarithm.
For every such choice one mark supplies the relation and the entire
tower, including sampled letters before any shear-stability assertion. -/
theorem marked_tower (E : VectorExtension A)
    (cd : ∀ R : E.points, DenseRange (fun j : ℤ =>
      pointSupport A.variety (j • E.project (fieldSource K) R).toMul) →
      CD17 A (E.project (fieldSource K) R) Ω)
    (him : ∃ i : K, i^2 = -1)
    (hMilne : A.MilneFiniteFlat)
    (hg : Q484.Division.milneGoodModel A)
    (het : letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
           letI : IsGalois K Ω := { }
           Q484.Division.milneNormalization Ω A)
    (params : E.parameters (Fin n)) (good : chartGood params)
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (basis : Module.Basis (Fin n) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (inclusion : ∀ x : exp.ker, comparison (1 ⊗ₜ[ℤ] x) = (x : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)))
    {p : ℕ} (hp : p.Prime)
    (eₚ : (Fin n → M) → E.ambientPoints M) (l : E.points →+ (Fin n → M))
    (presentation : sampledPresentation Ω p eₚ l params good) :
    ∃ (Z : E.total.left.Opens) (J : Type) (_ : Fintype J) (Y : J → Γ(E.total.left,Z)) (H : ℝ),
    0 < H ∧ ∀ W ∈ 𝓝 (0 : Fin n → M),
      ∃ (R : E.points) (f : MvPolynomial (Fin n) ℚ),
      DenseRange (fun j : ℤ => pointSupport A.variety
        (j • E.project (fieldSource K) R).toMul) ∧
      f ≠ 0 ∧ aeval (l R) f = 0 ∧
      eₚ (l R) = restrictPoints E.total (fieldPointArrow K M) R ∧
      (∀ t : M, ‖t‖ ≤ 1 → t • l R ∈ W) ∧
      (∀ N : ℕ, ¬ p ∣ N →
        N • eₚ ((N : M)⁻¹ • l R) = restrictPoints E.total (fieldPointArrow K M) R ∧
        ∀ j : ℕ, eₚ (((j : M) / (N : M)) • l R) = j • eₚ ((N : M)⁻¹ • l R)) ∧
      uniformReceiving (Ω := Ω) E eₚ (l R) Z Y H p R ∧
      ∃ (r : ℤ) (hx : pointSupport E.total (r • R).toMul ∈ Z),
        sampledModel (receivingRegular E Z Y hx) params good R ∧
        selectedTower (Ω := Ω) E R params good exp basis f p eₚ (l R)
          (receivingRegular E Z Y hx) H := by
  obtain ⟨m,u,i,hu,he,hm,hV,s,hs,q,hq,happ,a,b,t₀,w,δ,hδ,hdense,hbounds,hgen,
    haff,hall,F,closed,hF,hopen,hne,H,hH,select⟩ := presentation
  let Z := E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ
  let Y := totalCoords E hV δ s hs
    (localizedFamily δ t₀ w)
  refine ⟨Z,_,inferInstance,Y,H,hH,?_⟩
  intro W hW
  obtain ⟨R,f,hd,hf,hz,hpR,small,div,recv,r,hx,model⟩ := select W hW
  refine ⟨R,f,hd,hf,hz,hpR,small,div,recv,r,hx,model,?_⟩
  exact sampled_selection E R hd (cd R hd) him hMilne hg het params good exp hexp onto
    basis comparison inclusion f hf hp eₚ (l R) (receivingRegular E Z Y hx) H recv model

end Q484.Main
