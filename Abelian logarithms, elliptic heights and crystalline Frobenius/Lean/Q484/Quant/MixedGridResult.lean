import Q484.Quant.MixedAdjustedLabels
import Q484.Quant.MixedFixedNode
import Q484.Quant.FixedNode
import Q484.Quant.LayerParameters
import Q484.Quant.SmallLevel
import Q484.Quant.DivisionCost
import Q484.Quant.MovingPaper
import Q484.Quant.PaperPrecision
import Q484.Quant.LabelledSequence
import Q484.Quant.Selected
import Q484.Quant.UniformJoint
import Q484.Quant.MovingStage
import Q484.Quant.NodeWindow
import Q484.Stopping.SamplingModulus
import Q484.Quant.WindowProduct
import Q484.Quant.SectionBudget
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.Quant
open Q484.Mixed
open Q484.Main Q484.Upper Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Finset

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K} [AlgebraicGeometry.IsIntegral A.variety.left] {T : Type} [Fintype T]
    {I : Type} [Fintype I] [DecidableEq I] [DecidableEq T] [Nonempty I]

open Q484.Division
open Q484.Criterion Q484.Tensor MvPolynomial

variable {M : Type} [NormedField M] [CharZero M] {d u : ℕ} {E₀ : ℝ} {z : I → M}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def QuantitativeInput.MixedGenericResult [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    (x : QuantitativeInput d u E₀ z) (E : VectorExtension A) (R : E.points × Additive (T → Kˣ))
    (expM : (I → ℂ) →+ fieldRows E.total ℂ × Additive (T → ℂˣ)) (expDegree : ℕ)
    (p b D : ℕ) (A₀ : ℝ) (τ : ℂ) (U : Matrix I I ℂ) (v : I → ℂ) : Prop :=
    ∃ C : ℝ, 0 < C ∧ ScaleBound b u C ∧ ∃ (j q : ℕ → ℕ),
    let k := Fintype.card I * d
    let y := fun n => x.powerStage A₀ n (j n)
    let Y := fun n => x.powerStage A₀ n (u-1)
    let F := fun n => powerForms k τ U v C (Y n) (x.powerStage A₀ n) (j n)
    let P := fun n => primeWindowSet ⌊y n⌋₊
    let m := fun n => sampledIndex (F n) (P n) (q n)
    let N := fun n => (m n)^k
    (∀ᶠ n in atTop, j n < u ∧
      Module.finrank ℂ (equationSpace ℂ (F n)) ≤ u - j n ∧
      ConditionedAt (fun _ : Fin k => (Sum.inl () : Letter I)) (sample k τ U v)
        (F n) (P n) p k (naturalLevel C (Y n) (j n)) (q n) ∧
      powerLevel C (Y n) (j n) ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ 2 * powerLevel C (Y n) (j n)) ∧
    let e := expDegree
    ∃ Z : Finset ℕ, (∀ q ∈ Z, Nat.Prime q) ∧
    ∃ L : ℕ → IntermediateField K Ω,
    ∃ (_nf : ∀ r, NumberField (L r)) (_fin : ∀ r, FiniteDimensional K (L r))
      (_norm : ∀ r, Normal K (L r)) (_enum : ∀ r, Fintype (L r ≃ₐ[K] L r)),
    letI : ∀ r, FiniteDimensional K (L r) := _fin
    letI : ∀ r, Normal K (L r) := _norm
    letI : ∀ r, Fintype (L r ≃ₐ[K] L r) := _enum
    ∃ Q : ∀ r, vectorPoints E T (L r),
    ∃ label : ∀ r, (I → ZMod (N r)) →+ vectorPoints E T (L r),
    (∀ᶠ r in atTop,
        Module.finrank K (L r) ≤ N r ^ e ∧ unramifiedOutside K (L r) (Z ∪ (N r).primeFactors) ∧
        (Module.finrank ℚ (L r) : ℝ) + Q484.Division.rootDiscr (L r) ≤
          divisionBoundConstant K Z * (N r : ℝ) ^ (e + 1) ∧
        vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ) (vectorTower E T (L r) Ω (Q r)) = expM ((N r : ℂ)⁻¹ • v) ∧
        (∀ w, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ) (vectorTower E T (L r) Ω (label r w)) =
          periodValue expM (N r) w) ∧
        N r • Q r = vectorMarked E T R ∧
        Function.Injective (label r) ∧
        ∀ t : vectorPoints E T (L r), N r • t = 0 → ∃ w, label r w = t) ∧
    Tendsto m atTop atTop ∧
    (∀ᶠ n in atTop,
      Real.logb 2 (Module.finrank ℚ (L n) : ℝ) +
        Real.logb 2 |(NumberField.discr (L n) : ℝ)| / (Module.finrank ℚ (L n) : ℝ) ≤
      ((2 * (k * (e + 1) + 1) : ℕ) : ℝ) * Real.logb 2 (m n : ℝ)) ∧
    ∃ i w : ℕ, i < u ∧ w ≤ u-i ∧
    (∃ᶠ n in atTop, j n = i ∧ Module.finrank ℂ (equationSpace ℂ (F n)) = w) ∧
    ∀ {a : ℝ}, 0 < a →
    let yi := fun n => x.powerStage A₀ n i
    ∃ β lam : ℝ, 0 < β ∧ β < 1 ∧ 0 < lam ∧ lam * β < a ∧
    (∀ w : ℕ, w ≤ u-i → a*((1+x.θ)*(k:ℝ))*w < lam) ∧
    Tendsto (fun n => Real.log (stageD β lam (yi n)) / yi n) atTop (𝓝 0) ∧
    Tendsto (fun n => (x.rowBits A₀ 4 n i : ℝ) / Real.log (stageD β lam (yi n)))
      atTop (𝓝 0) ∧
    (1 ≤ i → Tendsto (fun n => Real.log (coeffHeight (x.f n)) /
        Real.log (stageD β lam (yi n))) atTop (𝓝 0)) ∧
    PaperScale m (fun n => ⌈stageD β lam (y n)⌉₊) ∧
    (∀ᶠ n in atTop, 40 * precision ((1+x.θ/2)*a/2) (m n) ⌈stageD β lam (y n)⌉₊ ≤
      30 * ((m n : ℝ) * stageD β lam (y n) ^ ((1 + x.θ) * a))) ∧
    (∀ᶠ n in atTop, ‖aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n))‖ ≤
      (2 : ℝ) ^ (-40 * ((m n : ℝ) * stageD β lam (y n) ^ ((1 + x.θ) * a)))) ∧
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∃ (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (TensorWord I k → ZMod l.val))
      (hB : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l)),
      ∀ᶠ n in atTop, (∀ [NeZero (N n)] (haux : q n ∣ N n) (hdv : ∀ l : ↥(P n), l.val ∣ N n)
        (hi : Function.Injective (label n))
        (ho : ∀ t : vectorPoints E T (L n), N n • t = 0 → ∃ u, label n u = t)
        (hf : ∀ g : L n ≃ₐ[K] L n, vectorAct E T g (N n • Q n) = N n • Q n)
        (z : ∀ l : ↥(P n), B n l →ₗ[ZMod l.val] W n l),
        letI := vectorAction E T (L n)
        letI : NumberField (L n) := towerNumberField K (L n)
        letI : IsGalois K (L n) := towerGalois K (L n)
        Nonempty (NodeOrbitData (fun _ : Fin k => (Sum.inl () : Letter I)) (P n) haux hdv
          (F n) (B n) (hB n) (globalOrdered (label n) hi ho (Q n) hf k)
          (groupCount β (y n)) ⌈y n⌉₊ z ((⌈stageD β lam (y n)⌉₊ : ℝ) ^ (-a)))) →


      let n₀ := naturalLevel C (x.powerStage A₀ n (u - 1)) (j n)
      let S := equationSpace ℂ (F n)
      let Λ := ((∏ l ∈ P n, l : ℕ) : ℝ)

      Metric.infDist (sample k τ U v) (S : Set _) ≤ ((2:ℝ)^(n₀^5))⁻¹ ∧
      (∀ w : I → ℂ, ∀ t ∈ S, tensorShear k w t ∈ S) ∧
      Real.log 2 / 40 * y n ≤ Real.log Λ ∧ Real.log Λ ≤ 3 * y n ∧
      (∀ [NeZero (N n)] (haux : q n ∣ N n) (hdv : ∀ l : ↥(P n), l.val ∣ N n)
        (σ : (L n ≃ₐ[K] L n) →* CoordinateAut (TensorWord I k) (N n))
        (g : L n ≃ₐ[K] L n) (t : ∀ l : ↥(P n), B n l →ₗ[ZMod l.val] W n l),
        let V := equationSpace ℚ (F n) ⊓ LinearMap.ker (integralForm ℚ (x.c n))
        FrequencyBudget ((samplingSubgroup (fun _ : Fin k => (Sum.inl () : Letter I))
          (P n) haux hdv (fun p => pulledGraph (hB n p) (t p))).map
            (σ g).toAddEquiv.toAddMonoidHom)
          ((rationalLattice V).toAddSubgroup.map (reduceIntegral (N n))) (∏ l ∈ P n, l)) ∧
        coeffHeight (x.f n) ≤ (m n : ℝ) ∧
        Λ ^ (2*b) ≤ (m n : ℝ) ^ ((1:ℝ)/20) ∧
        2 ≤ Module.finrank ℂ S ∧
        (∀ w : Fin k → Letter I,
          localPair 1 ((2:ℝ) ^ (-40 * precision ((a+x.θ*a/2)/2) (m n) ⌈stageD β lam (y n)⌉₊))
            (pureCoordinates _ (jetDirection I M) w)
            (aeval z (jetTensor _ (fun i => (x.a n i : ℚ)) (jetDirection I ℚ)
              (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)) w))) ∧
        ∀ t : ℕ, 0 < t → t ≤ (m n)^D →
        ∀ trace : TraceData (aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n))) S (x.form n)
          (fun _ : Option (I → Fin t) => 1)
          (fun i => aeval (gridPoint (x.a n) i) (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)))
          (gridJet k τ U (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)) (x.a n))
          none ((2:ℝ)^((m n)^4))⁻¹, ¬ TraceCongruences trace

end Q484.Quant

namespace Q484.Quant
open Q484.Mixed
open Q484.Main Q484.Upper Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Finset

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K} [AlgebraicGeometry.IsIntegral A.variety.left] {T : Type} [Fintype T]
    {I : Type} [Fintype I] [DecidableEq I] [DecidableEq T] [Nonempty (I ⊕ T)]

open Q484.Division
open Q484.Criterion Q484.Tensor MvPolynomial

variable {M : Type} [NormedField M] [CharZero M] {d u : ℕ} {E₀ : ℝ} {z : (I ⊕ T) → M}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 4096 in
def QuantitativeInput.MixedGridResult [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    (x : QuantitativeInput d u E₀ z) (E : VectorExtension A) (R : E.points × Additive (T → Kˣ))
    (expE : (I → ℂ) →+ fieldRows E.total ℂ) (p b D : ℕ) (A₀ : ℝ)
    (τ : ℂ) (U : Matrix (I ⊕ T) (I ⊕ T) ℂ) (v : (I ⊕ T) → ℂ) : Prop :=
    x.MixedGenericResult (Ω := Ω) E R (complexProductExp expE)
      (Fintype.card I ^ 2 + Fintype.card I + 1 + Fintype.card T) p b D A₀ τ U v
end Q484.Quant
