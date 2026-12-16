import Q484.Main.SamplingData
import Q484.Smooth.OrbitShift
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.JointCrystal
open Q484.Main
open Q484.Readout Q484.Scales Topology
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] VectorExtension.ambientTopology
set_option maxRecDepth 4096

private theorem curve_sampling_shift {N d : ℕ} [NeZero N]
    {Y T L R W' : Type} [Field L] [Fintype Y] [DecidableEq Y] [Fintype T] [DecidableEq T]
    [Fintype R] [DecidableEq R] [Fintype W'] [DecidableEq W']
    (shift : R → ℤ) (left : Matrix Y (W' × (R → Fin N)) ℂ)
    (right : Matrix (W' × (R → Fin N)) Y ℂ) (hinv : left * right = 1)
    (S : Finset (Fin d → ℕ)) (idx : Y ≃ T × ↥S) (p : Equiv.Perm T)
    (U : Matrix Y Y L) (τ : L →+* ℂ) (cost : ℕ) (b : T → (Fin d → ℕ) → ℂ)
    (ε : ℝ)
    (hrec : ∀ j (x : W' × (R → Fin N)), x.2 ∉ crossingRows N (-shift) →
      left j (registerPerm N W' shift x) = (shiftedJet S idx p b * left) j x)
    (hshift : ∃ L' E' : Matrix Y Y ℂ, U.map τ = shiftedJet S idx p b + L' + E' ∧
      L'.rank ≤ cost ∧ ∀ i j, ‖E' i j‖ ≤ ε) :
    ∃ L' E' : Matrix Y Y ℂ, U.map τ = left * blockShiftLetter N W' shift * right + L' + E' ∧
      L'.rank ≤ cost + Fintype.card W' * (crossingRows N (-shift)).card ∧ ∀ i j, ‖E' i j‖ ≤ ε := by
  let P' := left * blockShiftLetter N W' shift * right
  have hp (i j : Y) : ‖P' i j‖ ≤ ∑ a, ∑ k, ‖P' a k‖ := by
    refine (Finset.single_le_sum (f := fun k => ‖P' i k‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun a => ∑ k, ‖P' a k‖)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  obtain ⟨L',E',he,hr,_,he'⟩ := orbitShift shift left right hinv S idx p U τ cost b hp hrec hshift
  exact ⟨L',E',he,hr,he'⟩

/-- Simultaneous interpolation on a fixed labelled division grid. -/
def curveWindowSampling {K L Ω : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field L]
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
    (bad : Finset (FullGrid (Fin n) N))
    : Prop :=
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
          jetPresentation S idx p (algebraMap K L imagRoot) bits D rad z U ∧
          (∀ y x, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 L)} *
            ((I (p.symm (idx y).1))^D * ((I (p.symm (idx y).1))^a * Ideal.span {(b₀ : 𝓞 L)})^J * factorialIdeal J)) (U y x)) ∧
          (∀ (ψ : L →+* ℂ) y x, ‖ψ (U y x)‖ ≤
            (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
              (B * Real.exp ‖δ‖ + 2 / (2 : ℝ) ^ bits)) * ((rowHeight C Q label (p.symm (idx y).1) ψ * 2 ^ n)^D / rad (p.symm (idx y).1) ψ ^ J)) ∧
          ∀ (g : L ≃ₐ[K] L) {R W' : Type} [Fintype R] [DecidableEq R] [Fintype W'] [DecidableEq W']
            (shift : R → ℤ) (left : Matrix Y (W' × (R → Fin N)) ℂ)
            (right : Matrix (W' × (R → Fin N)) Y ℂ),
            left * right = 1 →
            (∀ j (x : W' × (R → Fin N)), x.2 ∉ crossingRows N (-shift) →
              left j (registerPerm N W' shift x) =
                (shiftedJet S idx p (fun y => b (fullGridPerm label hi ho Q hf g y)) * left) j x) →
            ∃ M₀ E₀ : Matrix Y Y ℂ, U.map (τ.comp g.toRingEquiv.toRingHom) =
              left * blockShiftLetter N W' shift * right + M₀ + E₀ ∧
              M₀.rank ≤ bad.card * S.card + Fintype.card W' * (crossingRows N (-shift)).card ∧
              ∀ y x, ‖E₀ y x‖ ≤ err / r ^ J

theorem curve_window_sampling {K L Ω : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field L]
    [NumberField L] [Field Ω] [Algebra K L] [Algebra K Ω] [Algebra L Ω]
    [IsScalarTower K L Ω] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {ρ : Type} [Fintype ρ] {x₀ : fieldSource K ⟶ E.total}
    : ∀ (C : RegularChart E.total x₀ ρ) (params : E.parameters (Fin n)) (good : chartGood params)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (D₀ d : ℕ) (P Q₀ : ℝ) (u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (H : ℝ) (a b₀ m₀ : ℕ) (M₁ : ℝ) (c a₂ a₁ : ℕ) (C₀ C₁ C₂ : ℝ) (M : ℕ)
    (eta W r : ℝ) (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
    (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
    (bad : Finset (FullGrid (Fin n) N))
    (_ : levelSampling (Ω := Ω) C params good period mark D₀ d P Q₀ u H a b₀ m₀ M₁ c a₂ a₁ C₀ C₁ C₂ M eta W r Q label hi ho hf bad),
    curveWindowSampling (Ω := Ω) C params good period mark D₀ d P Q₀ u H a b₀ m₀ M₁ c a₂ a₁ C₀ C₁ C₂ M eta W r Q label hi ho hf bad := by
  intro C params good period mark D₀ d P Q₀ u H a b₀ m₀ M₁ c a₂ a₁ C₀ C₁ C₂ M eta W r Q label hi ho hf bad hsample
  unfold curveWindowSampling
  unfold levelSampling at hsample
  intro t g l i e
  specialize hsample i e
  obtain ⟨I,weight,hI,hcost,hmax,hpos,hbudget,harch,hzdata⟩ := hsample
  obtain ⟨z,hdir,hz,h0,ht,hletter⟩ := hzdata
  refine ⟨I,weight,hI,hcost,hmax,hpos,hbudget,harch,?_⟩
  intro rad
  refine ⟨z,hdir,hz,h0,ht,?_⟩
  intro τ J Y _ _ imagRoot himag H' m a₀ δ hper hδ L₀ hL hm bits err S hS herr idx p
    A₀ D B₀ T mass B H₀ b hmass hsize hprice
  obtain ⟨U,hu,hden,hbound,hshift⟩ := hletter J imagRoot himag H' m a₀ δ hper hδ L₀ hL hm
    bits S hS herr idx p hmass hsize hprice
  refine ⟨U,hu,hden,hbound,?_⟩
  intro σ R W' _ _ _ _ shift left right hinv hrec
  exact curve_sampling_shift shift left right hinv S idx p U
    (τ.comp σ.toRingEquiv.toRingHom) (bad.card * S.card)
    (fun y => b (fullGridPerm label hi ho Q hf σ y)) (err / r ^ J) hrec (hshift σ)

end Q484.JointCrystal


