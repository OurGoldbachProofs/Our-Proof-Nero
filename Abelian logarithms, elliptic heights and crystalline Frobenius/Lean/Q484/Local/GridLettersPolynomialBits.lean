import Q484.Local.LetterGridPolynomialBits
import Q484.Main.GridSelection
import Q484.PositiveSection.LetterGridFamilyPower
import Q484.PositiveSection.LetterGridDimensionPower
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Main
open Q484.Readout Q484.Division Q484.MovingCompare Finset
open scoped Fin.CommRing
open Q484.Main Q484.Scales Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

/-- One simultaneous choice for all letters and Galois conjugates on the actual jet set. -/
theorem grid_letters_polynomial_bits {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {n : ℕ}
    {ρ : Type} [Fintype ρ] {x₀ : fieldSource K ⟶ E.total}
    (C : RegularChart E.total x₀ ρ) (params : E.parameters (Fin n)) (good : chartGood params)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    : ∀ (D₀ d : ℕ) (P Q₀ : ℝ) (u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (H : ℝ) (a b₀ m₀ : ℕ) (M₁ : ℝ) (c a₂ a₁ : ℕ) (C₀ C₁ C₂ : ℝ)
    (scale aux : ℕ → ℕ) (F₀ : ℝ) (l b w₀ d₀ v : ℕ)
    (power budget z p ee height k cc Cinc : ℕ) [Fact p.Prime] (Z G G₀ : ℝ),
    0 < k → Fintype.card (Option (Fin n)) * Module.finrank K (lieSpace A.variety A.origin) ≤ cc →
    n = 2 * Module.finrank K (lieSpace A.variety A.origin) →
    0 ≤ H → 41 ≤ budget → d₀+2 ≤ budget → 0 ≤ G → 0 ≤ G₀ →
    PaperScale scale aux → k+69 ≤ d₀ → 1 ≤ F₀ → 0 ≤ C₀ → 0 ≤ C₁ → 0 < C₂ →
    0 ≤ P → 1 ≤ Q₀ → 0 < b₀ → 1 ≤ M₁ →
    b ≤ d₀ → w₀ ≤ d₀ → b*c ≤ d₀ → b*a₂ ≤ d₀ → b*a₁ ≤ d₀ →
    let t := baseCoordinates ℂ params good
    let g := Module.finrank K (lieSpace A.variety A.origin)
    ∀ᶠ j in atTop,
    let R := smoothR (scale j)
    let L₀ := F₀ * precision 0 (scale j) (aux j)
    let M := ⌈precision 0 (scale j) (aux j) * R ^ ((d₀+1:ℕ):ℝ)⌉₊
    let eta := (R ^ b)⁻¹
    let W := R ^ w₀
    let r := 1 / R^v
    let N := scale j ^ power
    ∀ {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra K L] [Algebra K Ω]
      [Algebra L Ω] [IsScalarTower K L Ω] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ] [NeZero N]
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ v, label v = y)
    (hf : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
    (bad : Finset (FullGrid (Fin n) N)),
    levelSamplingBound (Ω := Ω) C params good period mark D₀ d P Q₀ u H a b₀ m₀ M₁ c a₂ a₁
      C₀ C₁ C₂ M eta W r Q label hi ho hf bad →
    ∀
    (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (hn : ¬p ∣ N)
    (fw : complexBallApproximation L) (hdisc : (Module.finrank ℚ L:ℝ) + Q484.Division.rootDiscr L ≤ Z*(scale j:ℝ)^z)
    (hg : 0 < g),
    gridSelection (E := E) C Q label place p g (⌈R^31⌉₊^2) cc ee height Cinc G₀ G →
    ∀ (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l),
      let τ := (conjugateEmbedding K L Ω 1).toRingHom
      ∀ {F : Type} [Fintype F] (J : ℕ) (_ : J ≤ scale j * ⌈R⌉₊^(k+65))
        (imagRoot : K) (_ : τ (algebraMap K L imagRoot) = Complex.I)
        (forms : F → Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ)
        (m : F → Option (Fin n) → Fin n → ℤ) (a₀ : F → ℤ) (δ : F → ℂ),
        (∀ w j y, forms w j (periodMatrix period t *ᵥ y) =
          2 * Real.pi * Complex.I * ∑ k, (m w j k : ℂ) * y k) →
        (∀ w, forms w none (t mark) = 2 * Real.pi * Complex.I * a₀ w + δ w) →
        (∀ w j k, ‖(m w j k : ℂ)‖ ≤ L₀) → (∀ w, ‖δ w‖ ≤ L₀) →
        let S := jetIndices l J
        ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (idx : Y ≃ FullGrid (Fin n) N × ↥S),
        let b := fun w => stationJetCoeff
          (fun x : FullGrid (Fin n) N =>
            Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue (a₀ w) (m w) x).val / N))
          (fun _ => fun j => characterDirection (forms w) (δ w) i (fun j => e j) (Pi.single j 1))
        ∃ raw : F → Matrix Y Y L,
          (∀ w, polynomialRowBits C params good Q label i e idx M (((n+1)*(D₀+d+2)+2)*(M+1)*(Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) + w₀ * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1) D₀ d Q₀ imagRoot ‖δ w‖ (raw w)) ∧
          (∀ w,
            ∀ σ : L ≃ₐ[K] L, ∃ M₀ E₀ : Matrix Y Y ℂ, (raw w).map (τ.comp σ.toRingEquiv.toRingHom) =
              shiftedJet S idx 1 (fun x => b w (fullGridPerm label hi ho Q hf σ x)) + M₀ + E₀ ∧
              M₀.rank ≤ bad.card * S.card ∧ ∀ y x, ‖E₀ y x‖ ≤ (1/2 : ℝ)^(M/4)) ∧
    let t' := 62*(g+1)+4
    let W := (scale j:ℝ)*R^((budget+t'+130:ℕ):ℝ)
    ∃ U : Matrix Y Y L,
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (cc:ℝ)) ∧
      letterRates p place W (fun i : Option F => Option.elim i 1 raw * U) ∧
      ∀ {n' l' : ℕ} (x : ℝ) (digits : Fin (n'*l') × Bool → ℤ → List (Option F)),
        (∀ t' y, (digits t' y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n') (l := l') x (fun i => Option.elim i 1 raw * U) digits W ((2:ℝ)^W)) := by
  intro D₀ d P Q₀ u H a b₀ m₀ M₁ c a₂ a₁ C₀ C₁ C₂ scale aux F₀ l b w₀ d₀ v
    power budget z p ee height k cc Cinc _ Z G G₀ hk hcg hdim hH hC hd hG hG₀
    hscale hd₀ hF hC₀ hC₁ hC₂ hP hQ₀ hb₀ hM₁ hb hw hc h₂ h₁ t g
  filter_upwards [letterGridPolynomialBits C params good period mark D₀ d P Q₀ u H a b₀ m₀ M₁ c a₂ a₁
    C₀ C₁ C₂ scale aux F₀ l b w₀ d₀ v power budget z p ee height k cc Z G G₀ hH hC hd hG hG₀
    hscale hd₀ hF hC₀ hC₁ hC₂ hP hQ₀ hb₀ hM₁ hb hw hc h₂ h₁,
    letterGridDimensionPower hscale n l power hk] with j letters dim
  intro R L₀ M eta W r N L Ω _ _ _ _ _ _ _ _ _ _ Q label hi ho hf bad hlevel
    place _ _ hn fw hdisc hg sel
  obtain ⟨q,accept,arch,hq,hs,hinc,hrep,ht,ha,hw',hheight,hrecv,other⟩ := sel
  let s := ⌈R^31⌉₊^2
  have spos : 0 < s := lt_of_lt_of_le (Nat.mul_pos Fintype.card_pos hg) (hcg.trans hs)
  let _ : NeZero s := ⟨spos.ne'⟩
  obtain ⟨loci,hbad,cert⟩ := other (T := Fin s)
  have hA : Fintype.card (Fin n → ZMod N) = N ^ (2*g) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, hdim]
  have hsz : Fintype.card (Fin s) = s := Fintype.card_fin _
  have result := letters (Ω := Ω) Q label hi ho hf bad hlevel place hn (T := Fin s)
    fw hdisc hsz (Cinc := Cinc) (NeZero.pos N) hg hA loci hbad q hq (hs.trans hsz.ge) hcg
    (by simpa only [Fintype.card_fin] using hinc) (by simpa only [Fintype.card_fin] using hrep) (by simpa only [Fintype.card_fin] using ht)
    accept arch ha hw' hheight hrecv cert
  intro i e τ F _ J hJ imagRoot himag forms m a₀ δ hper hmark hm hδ
  obtain ⟨hS,hcard⟩ := dim J hJ
  exact result i e (jetIndices l J) hS imagRoot himag forms m a₀ δ hper hmark hm hδ hcard

end Q484.Main
