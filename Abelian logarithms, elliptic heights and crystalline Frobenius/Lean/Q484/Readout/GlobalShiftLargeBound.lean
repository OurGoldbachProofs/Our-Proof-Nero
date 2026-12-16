import Q484.Readout.GlobalScaledLargeBound
import Q484.Readout.ShiftPhysical
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Readout
open Q484.Readout
open Q484.Main Q484.Scales Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem globalShift_largeBound {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {n : ℕ}
    {ρ : Type} [Fintype ρ] {x₀ : fieldSource K ⟶ E.total}
    (C : RegularChart E.total x₀ ρ) (params : E.parameters (Fin n)) (good : chartGood params)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    : ∀ (D₀ d : ℕ) (P Q₀ : ℝ) (u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (H : ℝ) (a b₀ m₀ : ℕ) (M₁ : ℝ) (c a₂ a₁ : ℕ) (C₀ C₁ C₂ : ℝ)
    (scale aux : ℕ → ℕ) (α F₀ : ℝ) (l b w₀ d₀ v k : ℕ),
    PaperScale scale aux → 0 ≤ α → (0 < α ∨ k+49 ≤ d₀) → 1 ≤ F₀ → 0 ≤ C₀ → 0 ≤ C₁ → 0 < C₂ →
    0 ≤ P → 1 ≤ Q₀ → 0 < b₀ → 1 ≤ M₁ →
    b ≤ d₀ → w₀ ≤ d₀ → b*c ≤ d₀ → b*a₂ ≤ d₀ → b*a₁ ≤ d₀ →
    let t := baseCoordinates ℂ params good
    let g := Module.finrank K (lieSpace A.variety A.origin)
    ∀ᶠ j in atTop,
    let R := smoothR (scale j)
    let L₀ := F₀ * precision α (scale j) (aux j)
    let M := ⌈precision α (scale j) (aux j) * R ^ ((d₀+1:ℕ):ℝ)⌉₊
    let eta := (R ^ b)⁻¹
    let W := R ^ w₀
    let D := ((n+1) * (D₀ + d + 2) + 2) * (M + 1)
    let bits := D * (Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) + w₀ * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1
    let B := Real.exp (((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * M)
    let r := 1 / R^v
    ∀ {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra K L] [Algebra K Ω]
      [Algebra L Ω] [IsScalarTower K L Ω] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ] {N : ℕ} [NeZero N]
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
    (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
    (bad : Finset (FullGrid (Fin n) N)),
    levelSamplingBound (Ω := Ω) C params good period mark D₀ d P Q₀ u H a b₀ m₀ M₁ c a₂ a₁
      C₀ C₁ C₂ M eta W r Q label hi ho hf bad →
    0 < r → r ≤ 1 →
    ∀ h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n),
    let i := h.symm (.inl ())
    let e := Q484.Readout.shiftBlock h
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
      ∀ {F : Type} (freq : F → Fin l → ℤ) (J : ℕ) (_ : J ≤ scale j * ⌈R⌉₊^(k+45))
        (imagRoot : K) (_ : τ (algebraMap K L imagRoot) = Complex.I),
        (∀ w j k, ‖(shiftFreq (shiftBaseFreq h) (freq w) j k : ℂ)‖ ≤ L₀) →
        (∀ w, ‖shiftDelta (shiftBasisDelta h period t mark) (freq w)‖ ≤ L₀) →
        let S := jetIndices l J
        let Y := JetIndex l J × FullGrid (Fin n) N
        let idx := globalJetOrder (FullGrid (Fin n) N) l J
        ∃ U : F → Matrix Y Y L,
          (∀ w, jetPresentationBound S idx 1 (algebraMap K L imagRoot) bits D rad z (U w) (B * Real.exp ‖shiftDelta (shiftBasisDelta h period t mark) (freq w)‖ + 2 / (2 : ℝ) ^ bits) ∧
            (∀ y x, IdealClears (letterIdeal (I (idx y).1) bits D a b₀ J) (U w y x)) ∧
            ∀ σ : L ≃ₐ[K] L, ∃ M₀ E₀ : Matrix Y Y ℂ, (U w).map (τ.comp σ.toRingEquiv.toRingHom) =
              shiftedJet S idx 1 (fun x => physicalJet (N := N) h period t mark (freq w) (fullGridPerm label hi ho Q hf σ x)) + M₀ + E₀ ∧
              M₀.rank ≤ bad.card * S.card ∧ ∀ y x, ‖E₀ y x‖ ≤ (1/2 : ℝ)^(M/4)) ∧
          (∀ x, jointEnvelope (K := L)
            (fun q => ∃ w y z, (idx y).1 = x ∧ U w y z = q)
            (letterCost bits D a b₀ J n (Fintype.card (Unit ⊕ (Option (Fin n) × ρ)))
              m₀ B L₀ r M₁ (H * (1 + Real.log N) + Real.log N) (H * (1 + Real.log N)))) ∧
          ∀ w (ψ : L →+* ℂ) y x, ‖ψ (U w y x)‖ ≤
      (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
        (B * Real.exp ‖shiftDelta (shiftBasisDelta h period t mark) (freq w)‖ + 2 / (2 : ℝ)^bits)) *
      ((rowHeight C Q label (idx y).1 ψ * 2 ^ n)^D / rad (idx y).1 ψ ^ J) := by
  intro D₀ d P Q₀ u H a b₀ m₀ M₁ c a₂ a₁ C₀ C₁ C₂ scale aux α F₀ l b w₀ d₀ v k
    hscale hα hd₀ hF hC₀ hC₁ hC₂ hP hQ₀ hb₀ hM₁ hb hw hc h₂ h₁ t g
  filter_upwards [globalScaledLargeBound C params good period mark D₀ d P Q₀ u H a b₀ m₀ M₁ c a₂ a₁
    C₀ C₁ C₂ scale aux α F₀ l b w₀ d₀ v k hscale hα hd₀ hF hC₀ hC₁ hC₂ hP hQ₀ hb₀ hM₁
    hb hw hc h₂ h₁] with j hj
  intro R L₀ M eta W D bits B r L Ω _ _ _ _ _ _ _ _ _ N _ Q label hi ho hf bad hlevel hr hr' h i e
  obtain ⟨I,weight,hI,hcost,hmax,hpos,hweight,harch,z,hdir,hz,h0,ht,hletter⟩ :=
    hj (Ω := Ω) Q label hi ho hf bad hlevel hr hr' i e
  refine ⟨I,weight,hI,hcost,hmax,hpos,hweight,harch,z,hdir,hz,h0,ht,?_⟩
  intro τ F freq J hJ imagRoot himag hm hδ S Y idx
  have hs : ∀ k ∈ S, (∑ l, k l) ≤ J := fun k hk => ((mem_jetIndices l J k).mp hk).le
  exact hletter (F := F) J hJ S hs idx imagRoot himag
    (fun w => shiftForms (shiftBasisForm h period t) (freq w))
    (fun w => shiftFreq (shiftBaseFreq h) (freq w))
    (fun w => shiftMark (shiftBaseMark h) (freq w))
    (fun w => shiftDelta (shiftBasisDelta h period t mark) (freq w))
    (fun w => shiftBasis_per h period t (freq w))
    (fun w => shiftBasis_mark h period t mark (freq w)) hm hδ

end Q484.Readout


