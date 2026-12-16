import Q484.Local.LevelReceivingFamily
import Q484.Readout.ScaledFamily
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Local
open Q484.Division IsDedekindDomain Q484.Readout
open Q484.Main Q484.Scales Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem scaledReceivingFamily {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {n : ℕ}
    {ρ : Type} [Fintype ρ] {x₀ : fieldSource K ⟶ E.total}
    (C : RegularChart E.total x₀ ρ) (params : E.parameters (Fin n)) (good : chartGood params)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (e₀ Cbad : ℕ)
    : ∀ (D₀ d : ℕ) (P Q₀ : ℝ) (u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (H : ℝ) (a b₀ m₀ : ℕ) (M₁ : ℝ) (c a₂ a₁ : ℕ) (C₀ C₁ C₂ : ℝ)
    (scale aux : ℕ → ℕ) (α F₀ : ℝ) (l b w₀ d₀ v : ℕ),
    PaperScale scale aux → 0 ≤ α → (0 < α ∨ 42 ≤ d₀) → 1 ≤ F₀ → 0 ≤ C₀ → 0 ≤ C₁ → 0 < C₂ →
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
    levelSampling (Ω := Ω) C params good period mark D₀ d P Q₀ u H a b₀ m₀ M₁ c a₂ a₁
      C₀ C₁ C₂ M eta W r Q label hi ho hf bad →
    ¬p ∣ N →
    (∀ v : ↥(primesOverFinset place (𝓞 L)), ∃ s : Finset (FullGrid (Fin n) N),
      s.card * N^2 ≤ Cbad * Nat.card (FullGrid (Fin n) N) ∧
      ∀ x ∉ s, ∃ hx : chartKeep C Q label x, ∀ j u,
        ‖algebraMap L (receiveField L p place v)
          (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (hx j))‖ ≤ (p : ℝ)^e₀) →
    0 < r → r ≤ 1 →
    ∃ discard : ↥(primesOverFinset place (𝓞 L)) → Finset (FullGrid (Fin n) N),
    (∀ v, (discard v).card * N^2 ≤ Cbad * Nat.card (FullGrid (Fin n) N)) ∧
    ∀ (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l),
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
      ∀ {F Y : Type} [Fintype Y] [DecidableEq Y]
        (J : ℕ) (_ : J ≤ jetOrder (scale j)) (S : Finset (Fin l → ℕ)) (_ : ∀ k ∈ S, (∑ l, k l) ≤ J)
        (idx : Y ≃ FullGrid (Fin n) N × ↥S)
        (imagRoot : K) (_ : τ (algebraMap K L imagRoot) = Complex.I)
        (forms : F → Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ)
        (m : F → Option (Fin n) → Fin n → ℤ) (a₀ : F → ℤ) (δ : F → ℂ),
        (∀ w j y, forms w j (periodMatrix period t *ᵥ y) =
          2 * Real.pi * Complex.I * ∑ k, (m w j k : ℂ) * y k) →
        (∀ w, forms w none (t mark) = 2 * Real.pi * Complex.I * a₀ w + δ w) →
        (∀ w j k, ‖(m w j k : ℂ)‖ ≤ L₀) → (∀ w, ‖δ w‖ ≤ L₀) →
        let b := fun w => stationJetCoeff
          (fun x : FullGrid (Fin n) N =>
            Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue (a₀ w) (m w) x).val / N))
          (fun _ => fun j => characterDirection (forms w) (δ w) i (fun j => e j) (Pi.single j 1))
        ∃ U : F → Matrix Y Y L,
          (∀ w, jetPresentation S idx 1 (algebraMap K L imagRoot) bits D rad z (U w) ∧
            (∀ y x, IdealClears (letterIdeal (I (idx y).1) bits D a b₀ J) (U w y x)) ∧
            ∀ σ : L ≃ₐ[K] L, ∃ M₀ E₀ : Matrix Y Y ℂ, (U w).map (τ.comp σ.toRingEquiv.toRingHom) =
              shiftedJet S idx 1 (fun x => b w (fullGridPerm label hi ho Q hf σ x)) + M₀ + E₀ ∧
              M₀.rank ≤ bad.card * S.card ∧ ∀ y x, ‖E₀ y x‖ ≤ (1/2 : ℝ)^(M/4)) ∧
          (∀ v w y, (idx y).1 ∉ discard v → ∀ x,
            ‖algebraMap L (receiveField L p place v) (U w y x)‖ ≤ (((p : ℝ)^e₀)^D * ((((p : ℝ)^e₀)^a * b₀)^J * J.factorial) * 2^bits)) ∧
          (∀ v w (test : Matrix Y Y (receiveField L p place v)) (R : ℝ), 0 ≤ R →
            (∀ y x, ‖test x y‖ ≤ R) → (∀ y, (idx y).1 ∈ discard v → ∀ x, test x y = 0) →
            ‖((U w).map (algebraMap L (receiveField L p place v)) * test).trace‖ ≤
              (((p : ℝ)^e₀)^D * ((((p : ℝ)^e₀)^a * b₀)^J * J.factorial) * 2^bits) * R) ∧
          (∀ x, jointEnvelope (K := L)
            (fun q => ∃ w y z, (idx y).1 = x ∧ U w y z = q)
            (letterCost bits D a b₀ J n (Fintype.card (Unit ⊕ (Option (Fin n) × ρ)))
              m₀ B L₀ r M₁ (H * (1 + Real.log N) + Real.log N) (H * (1 + Real.log N)))) ∧
          ∀ w (ψ : L →+* ℂ) y x, ‖ψ (U w y x)‖ ≤
      (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
        (B * Real.exp ‖δ w‖ + 2 / (2 : ℝ)^bits)) *
      ((rowHeight C Q label (idx y).1 ψ * 2 ^ n)^D / rad (idx y).1 ψ ^ J) := by
  intro D₀ d P Q₀ u H a b₀ m₀ M₁ c a₂ a₁ C₀ C₁ C₂ scale aux α F₀ l b w₀ d₀ v
    hscale hα hd₀ hF hC₀ hC₁ hC₂ hP hQ₀ hb₀ hM₁ hb hw hc h₂ h₁ t g
  have hs := scaledFamily C params good period mark D₀ d P Q₀ u H a b₀ m₀ M₁ c a₂ a₁ C₀ C₁ C₂
    scale aux α F₀ l b w₀ d₀ v hscale hα hd₀ hF hC₀ hC₁ hC₂ hP hQ₀ hb₀ hM₁ hb hw hc h₂ h₁
  filter_upwards [hs] with j hj
  intro R L₀ M eta W D bits B r L Ω _ _ _ _ _ _ _ _ _ N _ Q label hi ho hf bad hlevel hn hrows hr hr'
  choose discard hcard hrow using hrows
  refine ⟨discard,hcard,?_⟩
  intro i e
  obtain ⟨I,weight,hI,hcost,hmax,hpos,hbudget,harch,z,hdir,hz,h0,ht,hletter⟩ :=
    hj (Ω := Ω) Q label hi ho hf bad hlevel hr hr' i e
  refine ⟨I,weight,hI,hcost,hmax,hpos,hbudget,harch,z,hdir,hz,h0,ht,?_⟩
  intro τ F Y _ _ J hJ S hS idx imagRoot himag forms m a₀ δ hper hmark hm hδ b'
  obtain ⟨U,hU,henv,hraw⟩ := hletter J hJ S hS idx imagRoot himag forms m a₀ δ hper hmark hm hδ
  have hv : ∀ v w y, (idx y).1 ∉ discard v → ∀ x,
      ‖algebraMap L (receiveField L p place v) (U w y x)‖ ≤ (((p : ℝ)^e₀)^D * ((((p : ℝ)^e₀)^a * b₀)^J * J.factorial) * 2^bits) := by
    intro v w y hy x
    obtain ⟨hk,hh⟩ := hrow v (idx y).1 hy
    exact goodRowValue C Q label p place v hn e₀ _ _ (hmax (idx y).1)
      (fun _ j u => hh j u) hb₀ ((hU w).2.1 y x)
  refine ⟨U,hU,hv,?_,henv,hraw⟩
  intro v w test R hR htest hzero
  exact supportedTrace p place v (fun y => (idx y).1) (discard v) (U w) _ (by positivity)
    (hv v w) test R hR htest hzero

end Q484.Local
