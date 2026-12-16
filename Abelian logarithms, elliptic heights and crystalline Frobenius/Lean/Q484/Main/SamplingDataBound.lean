import Q484.Readout.RowOrbitBound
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

/-- Simultaneous interpolation on a fixed labelled division grid. -/
def levelSamplingBound {K L Ω : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field L]
    [NumberField L] [Field Ω] [Algebra K L] [Algebra K Ω] [Algebra L Ω]
    [IsScalarTower K L Ω] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {ρ : Type} [Fintype ρ] {x₀ : fieldSource K ⟶ E.total}
    (C : RegularChart E.total x₀ ρ) (params : E.parameters (Fin n)) (good : chartGood params)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (D₀ d : ℕ) (P Q₀ : ℝ) (u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (H : ℝ) (a b₀ m₀ : ℕ) (M₁ : ℝ) (c a₂ a₁ : ℕ) (C₀ C₁ C₂ : ℝ) (M : ℕ)
    (eta W r : ℝ) (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
    (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
    (bad : Finset (FullGrid (Fin n) N)) : Prop :=
    let t := baseCoordinates ℂ params good
    let g := Module.finrank K (lieSpace A.variety A.origin)
    ∀ {l : ℕ} (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l),
    ∃ (I : FullGrid (Fin n) N → Ideal (𝓞 L)) (weight : FullGrid (Fin n) N → InfinitePlace L → ℝ),
      (∀ x, I x ≠ ⊥) ∧ (∀ x, normalizedLogNorm (I x) ≤ H * (1 + Real.log N) + Real.log N) ∧
      (∀ x, Q484.Local.maximalRow C Q label x (I x)) ∧
      (∀ x w, 0 ≤ weight x w) ∧
      (∀ x, coefficientCost ∅ (fun _ => 0) (weight x) ≤ H * (1 + Real.log N)) ∧
      (∀ x (w : InfinitePlace L), rowHeight C Q label x w.embedding ≤ 2 * Real.exp (weight x w)) ∧
    let rad := fun x ψ => rowGridRadius C Q label x ψ r M₁ m₀
    ∃ z : FullGrid (Fin n) N → (L →+* ℂ) → (Fin l → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ,
      gridDirections (E := E) C params good Q label e rad z ∧
      (∀ x ψ v, (∀ j, ‖v j‖ = 1) → ∀ l, ‖z x ψ v l‖ ≤ rowHeight C Q label x ψ * 2 ^ n) ∧
      (∀ x, chartKeep C Q label x → ∀ ψ v, (∀ l, ‖v l‖ = 1) →
        z x ψ v (.inl ()) = (x.1.val : ℂ) / N + (rad x ψ : ℂ) * v i) ∧
      (∀ x, chartKeep C Q label x → ∀ (ψ : L →+* ℂ) (v : Fin l → ℂ) j u w, (∀ l, ‖v l‖ = 1) →
        sectionTube C params good ψ (gridBlock Q label x j) (C.coord u)
          (fun l => (rad x ψ : ℂ) * v (e j l)) w → z x ψ v (.inr (j,u)) = w) ∧
      let τ := (conjugateEmbedding K L Ω 1).toRingHom
      ∀ (J : ℕ),
      ∀ {Y : Type} [Fintype Y] [DecidableEq Y]
        (imagRoot : K) (_ : τ (algebraMap K L imagRoot) = Complex.I)
        (H : Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ)
        (m : Option (Fin n) → Fin n → ℤ) (a₀ : ℤ) (δ : ℂ)
        (_ : ∀ j y, H j (periodMatrix period t *ᵥ y) =
          2 * Real.pi * Complex.I * ∑ i, (m j i : ℂ) * y i)
        (_ : H none (t mark) = 2 * Real.pi * Complex.I * a₀ + δ)
        (L₀ : ℝ) (_ : 1 ≤ L₀) (_ : ∀ a k, ‖(m a k : ℂ)‖ ≤ L₀)
        (bits : ℕ) {err : ℝ}
        (S : Finset (Fin l → ℕ)) (_ : ∀ k ∈ S, (∑ l, k l) ≤ J)
        (_ : 0 ≤ err)
        (idx : Y ≃ FullGrid (Fin n) N × ↥S) (p : Equiv.Perm (FullGrid (Fin n) N)),
        let A₀ := Real.exp (2 * ‖δ‖ + ∑ j, ‖characterDirection H δ i (fun j => e j) (Pi.single j 1)‖)
        let D := ((n+1) * (D₀ + d + 2) + 2) * (M + 1)
        let B₀ := C₂ * (M : ℝ)^g * Real.exp (C₂ * L₀ * (eta ^ c)⁻¹)
        let T := Real.exp (C₀ * L₀ * (eta ^ a₂)⁻¹) + B₀ * eta⁻¹ * (1/2 : ℝ)^M
        let mass := ∑ a, ∑ k, ‖(H a).comp ((period.trans t).toLinearMap.comp u) (Pi.single k 1)‖
        let B := (P * (B₀ * (1 + eta⁻¹) * Q₀^M)) ^ (n+1) * Real.exp mass
        let H₀ := ((n+1 : ℕ) : ℝ) * (B₀ * eta⁻¹) * T ^ (n+1) * Real.exp (mass * W) +
          2 * Real.exp (C₁ * L₀ * (eta ^ a₁)⁻¹) ^ (n+1)
        let b := stationJetCoeff
          (fun x : FullGrid (Fin n) N =>
            Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue a₀ m x).val / N))
          (fun _ => fun j => characterDirection H δ i (fun j => e j) (Pi.single j 1))
        8 * (mass * W) ≤ (M : ℝ) →
        8 * (‖δ‖ * W) ≤ (M : ℝ) →
        2 / (2 : ℝ) ^ bits * (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) * W ^ D) +
            (H₀ * Real.exp (‖δ‖ * W) + 2 * A₀) * (1 / 2 : ℝ) ^ M ≤ err →
        ∃ U : Matrix Y Y L,
          jetPresentationBound S idx p (algebraMap K L imagRoot) bits D rad z U
            (B * Real.exp ‖δ‖ + 2 / (2 : ℝ) ^ bits) ∧
          (∀ y x, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 L)} *
            ((I (p.symm (idx y).1))^D * ((I (p.symm (idx y).1))^a * Ideal.span {(b₀ : 𝓞 L)})^J * factorialIdeal J)) (U y x)) ∧
          (∀ (ψ : L →+* ℂ) y x, ‖ψ (U y x)‖ ≤
            (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
              (B * Real.exp ‖δ‖ + 2 / (2 : ℝ) ^ bits)) * ((rowHeight C Q label (p.symm (idx y).1) ψ * 2 ^ n)^D / rad (p.symm (idx y).1) ψ ^ J)) ∧
          ∀ g : L ≃ₐ[K] L, ∃ M₀ E₀ : Matrix Y Y ℂ, U.map (τ.comp g.toRingEquiv.toRingHom) =
            shiftedJet S idx p (fun x => b (fullGridPerm label hi ho Q hf g x)) + M₀ + E₀ ∧
            M₀.rank ≤ bad.card * S.card ∧ ∀ y x, ‖E₀ y x‖ ≤ err / r ^ J

/-- The good-row exceptions and all denominators are chosen before any
frequency, jet index, or translation is specified. -/
def sampledModelBound {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A} {n : ℕ} {ρ : Type} [Fintype ρ]
    {x₀ : fieldSource K ⟶ E.total} (C : RegularChart E.total x₀ ρ)
    (params : E.parameters (Fin n)) (good : chartGood params) (R₀ : E.points) : Prop :=
    ∀ (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
      (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ),
    complexExponential E exp → Function.Surjective exp →
    (∀ z : Fin n → ℂ, exp (period z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) →
    ∀ (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
      {scale aux : ℕ → ℕ}, PaperScale scale aux → ∀ {k : ℕ}, 0 < k →
    ∃ (D₀ d : ℕ) (P Q₀ : ℝ) (u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin n → ℂ)),
    0 ≤ P ∧ 1 ≤ Q₀ ∧ (∀ v, exp (period (u v)) = E.ambientKernel ℂ v) ∧
    ∃ H : ℝ, 0 ≤ H ∧
    ∃ (a b₀ m₀ : ℕ) (M₁ : ℝ), 0 < b₀ ∧ 1 ≤ M₁ ∧
    ∃ (B₃ T₃ : ℝ) (r₃ : ℕ), 1 ≤ B₃ ∧ 1 ≤ T₃ ∧
    ∃ (c a₂ a₁ : ℕ) (C₀ C₁ : ℝ), 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ᶠ b : ℕ in atTop,
    let R := fun j => smoothR (scale j)
    ∀ (α β : ℝ), 0 ≤ α → 0 ≤ β →
    let M₂ := fun j => ⌈precision α (scale j) (aux j) * R j ^ β⌉₊
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᶠ j in atTop,
    let N := scale j ^ k
    let eta := (R j ^ b)⁻¹
    let W := R j ^ (b*r₃+1)
    let r := 1 / R j ^ ((b*r₃+1)*m₀+b+2)
    0 < r ∧ r ≤ 1 ∧ 1 ≤ W ∧ 0 < N ∧ 0 < eta ∧ 8 * eta ≤ 1 ∧ ∀ [NeZero N],
    ∃ bad : Finset (FullGrid (Fin n) N),
    bad.card * ⌊R j⌋₊ ^ 40 ≤ 2 * Fintype.card (FullGrid (Fin n) N) ∧
    ∀ {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra K L] [Algebra K Ω]
      [Algebra L Ω] [IsScalarTower K L Ω] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
      (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
      (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
      (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
      (_ : towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total Q) = exp ((N : ℂ)⁻¹ • mark))
      (_ : ∀ v, towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total (label v)) =
        periodValue (exp.comp period.toLinearMap.toAddMonoidHom) N v)
      (_ : N • Q = restrictPoints E.total (fieldPointArrow K L) R₀),
      levelSamplingBound (Ω := Ω) C params good period mark D₀ d P Q₀ u H a b₀ m₀ M₁ c a₂ a₁ C₀ C₁
        C₂ (M₂ j) eta W r Q label hi ho hf bad

end Q484.Main
