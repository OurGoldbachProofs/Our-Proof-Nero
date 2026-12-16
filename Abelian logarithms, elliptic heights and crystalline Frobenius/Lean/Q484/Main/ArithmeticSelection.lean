import Q484.Main.FixedMarkedSelection
import Q484.Main.PeriodSelection
import Q484.Main.FourTests

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical TensorProduct
open MvPolynomial Matrix Module Asymptotics Q484.Criterion
namespace Q484.Main
open Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Q484.Upper

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K}
    {Idx : Type} [Fintype Idx] [DecidableEq Idx] [Nonempty Idx]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]

set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

include ac nf in
theorem arithmetic_selection (E : VectorExtension A) (R : E.points)
    (hdense : DenseRange (fun n : ℤ =>
      pointSupport A.variety (n • E.project (fieldSource K) R).toMul))
    (cd : CD17 A (E.project (fieldSource K) R) Ω)
    (him : ∃ i : K, i^2 = -1)
    (hMilne : A.MilneFiniteFlat)
    (hg : Q484.Division.milneGoodModel A)
    (het : letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
           letI : IsGalois K Ω := { }
           Q484.Division.milneNormalization Ω A)
    (hFW : ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (T : Finset ℕ),
      Q484.Division.fwDifferentBound K L T)
    (exp : V →+ fieldRows E.total ℂ) (onto : Function.Surjective exp)
    (basis : Module.Basis Idx ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] V)
    (inclusion : ∀ x : exp.ker, comparison (1 ⊗ₜ[ℤ] x) = (x : V))
    (t : V ≃ₗ[ℂ] (Idx → ℂ)) (f : MvPolynomial Idx ℚ) (hf : f ≠ 0)
    {p : ℕ} (hp : p.Prime) :
    let τ := (2 : ℂ) * Real.pi * Complex.I
    let power := max 2 f.totalDegree
    let k := Fintype.card Idx * power
    let d := Fintype.card (Fin k → Letter Idx)
    let b := 100 * d * k
    ∃ (i : K) (S : Finset ℕ) (e : (Idx → ℂ) ≃ₗ[ℂ] V) (u : V)
      (a : Idx → ℤ) (c : (Fin k → Letter Idx) → ℚ) (j q : ℕ → ℕ),
      let U := scaledPeriod e t τ
      let v := t u
      i^2 = -1 ∧ algebraMap K ℂ i = Complex.I ∧ (∀ l ∈ S, Nat.Prime l) ∧
      2 ≤ k ∧ 0 < b ∧ τ ≠ 0 ∧
      (∀ z : Idx → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ n : ℤ, z i = n) ∧
      exp u = towerPoints K Ω ℂ E.total (restrictPoints E.total (fieldPointArrow K Ω) R) ∧
      IsUnit U.det ∧ (∀ i, e (Pi.single i 1) = (basis i : V)) ∧
      periodComparison (periodMatrix e t) v (τ, -(U *ᵥ v), U) =
        (τ, 0, τ • (1 : Matrix Idx Idx ℂ)) ∧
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
        N r ^ (Fintype.card Idx ^ 2 + Fintype.card Idx + 1)) ∧
      (∀ᶠ r in atTop, ∃ Q : fieldRows E.total Ω,
        N r • Q = restrictPoints E.total (fieldPointArrow K Ω) R ∧
        L r = Q484.Division.levelField (N r) Q ∧
        (L r).fixingSubgroup = Q484.Division.divStabilizer K Ω (N r) Q) ∧
      (∀ᶠ r in atTop, letI : NumberField (L r) := towerNumberField K (L r)
        Q484.Division.unramifiedOutside K (L r) (S ∪ (N r).primeFactors) ∧
        (Module.finrank ℚ (L r) : ℝ) + Q484.Division.rootDiscr (L r) ≤
          Q484.Division.divisionBoundConstant K S * (m r : ℝ) ^
            (k * (Fintype.card Idx ^ 2 + Fintype.card Idx + 1 + 1))) ∧
      ∃ (Q : ∀ r, fieldRows E.total (L r))
        (label : ∀ r, (Idx → ZMod (N r)) →+ fieldRows E.total (L r))
        (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (TensorWord Idx k → ZMod l.val))
        (hB : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l)),
      (∀ᶠ r in atTop, emb (towerPoints K (L r) Ω E.total (Q r)) = exp ((N r : ℂ)⁻¹ • u)) ∧
      (∀ᶠ r in atTop, ∀ y, emb (towerPoints K (L r) Ω E.total (label r y)) =
        periodValue (exp.comp e.toLinearMap.toAddMonoidHom) (N r) y) ∧
      (∀ᶠ r in atTop,
        N r • towerPoints K (L r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) R ∧
        Function.Injective (label r) ∧
        ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ y, label r y = t) ∧
      ((∀ᶠ r in atTop,
        ∀ [NeZero (N r)] (haux : q r ∣ N r) (hdv : ∀ l : ↥(P r), l.val ∣ N r)
          (hi : Function.Injective (label r))
          (ho : ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ x, label r x = t)
          (hf : ∀ g : L r ≃ₐ[K] L r, g • (N r • Q r) = N r • Q r)
          (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
          letI : NumberField (L r) := towerNumberField K (L r)
          letI : IsGalois K (L r) := towerGalois K (L r)
          Nonempty (NodeOrbitData (fun _ : Fin k => (Sum.inl () : Letter Idx)) (P r) haux hdv
            (F r) (B r) (hB r) (globalOrdered (label r) hi ho (Q r) hf k)
            (Q484.Scales.count b r (j r)) (window b r (j r)) z ((degree b r (j r) : ℝ)^(-(1 / (b : ℝ)))))) →
        (∀ᶠ r in atTop, ∀ z ∈ equationSpace ℂ (F r), ∀ x : Idx → ℂ,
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
      ∀ [NeZero N], ∃ S : AddSubgroup (TensorWord Idx k → ZMod N),
        S.index = m r ∧
        (∀ [Fintype S], sampledBounds (sample k τ U v) (m r) k N S) ∧
        ∀ g : CoordinateAut (TensorWord Idx k) N,
          FrequencyBudget (S.map g.toAddEquiv.toAddMonoidHom)
            ((rationalLattice V).toAddSubgroup.map (reduceIntegral N)) (degree b r (j r))) := by
  intro τ power k d b
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  letI : IsGalois K Ω := { }
  obtain ⟨S,hS,allP⟩ := Q484.Division.milneMarkedField_of_normalization Ω A hg het
  obtain ⟨i,hi,hiC,hiL⟩ := towerEmbedding_imaginary (Ω := Ω) him
  obtain ⟨e,u,a,c,j,q,hk,hb,hτ,ker,hu,hU,he,hcmp,ha,read,hN,hD,h⟩ :=
    period_selection Ω E R exp onto basis comparison inclusion t f hf hp
  refine ⟨i,S,e,u,a,c,j,q,hi,hiC,hS,hk,hb,hτ,ker,hu,hU,he,hcmp,ha,read,hN,hD,h,?_⟩
  intro emb F P m N W
  obtain ⟨L,hfin,hnorm,enum,roots,size,hfield,grow,Q,label,B,hB,hQ,hl,hdata,solve⟩ :=
    fixed_marked_selection E R hdense cd rfl h hb le_rfl hMilne S hS (allP _) hFW
      e exp onto ker u hu
  refine ⟨L,hfin,hnorm,enum,fun r => hiL (L r),roots,size,hfield,grow,Q,label,B,hB,hQ,hl,hdata,?_⟩
  intro orbit
  have stable := solve orbit
  refine ⟨stable,fun D => ?_⟩
  exact four_tests (k := k) (lt_of_lt_of_le (by decide : 0 < (2:ℕ)) hk) hτ hU.ne_zero
    (t u) f a c _ (pow_ne_zero _ hU.ne_zero)
    ha read D hb rfl hN h stable

end Q484.Main
