import Q484.Local.PolynomialRowBits
import Q484.Readout.ShiftOrder
import Q484.PositiveSection.LetterReindexOption
import Q484.Readout.GlobalScaledLargeBound
import Q484.PositiveSection.LetterGridWordsPowerRate
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.PositiveSection
open Q484.Readout Q484.Division Q484.MovingCompare Finset
open scoped Fin.CommRing
open Q484.Main Q484.Scales Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem letterGridPolynomialBits {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {n : ℕ}
    {ρ : Type} [Fintype ρ] {x₀ : fieldSource K ⟶ E.total}
    (C : RegularChart E.total x₀ ρ) (params : E.parameters (Fin n)) (good : chartGood params)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    : ∀ (D₀ d : ℕ) (P Q₀ : ℝ) (u : (Fin E.degree → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (H : ℝ) (a b₀ m₀ : ℕ) (M₁ : ℝ) (c a₂ a₁ : ℕ) (C₀ C₁ C₂ : ℝ)
    (scale aux : ℕ → ℕ) (F₀ : ℝ) (l b w₀ d₀ v : ℕ)
    (power budget z p ee height k cc : ℕ) [Fact p.Prime] (Z G G₀ : ℝ),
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
    {T : Type} [Fintype T] [Nonempty T] [DecidableEq T]
    (fw : complexBallApproximation L) (hdisc : (Module.finrank ℚ L:ℝ) + Q484.Division.rootDiscr L ≤ Z*(scale j:ℝ)^z)
    (hsz : Fintype.card T = ⌈R^31⌉₊^2) {Cinc : ℕ} (hN : 0 < N) (hg : 0 < g)
    (hA₀ : Fintype.card (Fin n → ZMod N) = N ^ (2*g))
    (loci : ∀ K : Finset T, (Option (Fin n)) → Finset (↥K → (Fin n → ZMod N)))
    (hbad : ∀ K : Finset T, K.card = g+1 → ∀ j,
      (loci K j).card ≤ Cinc * N ^ (2 * (g + (g+1)*(g-1))))
    (q : ℕ)
    (hq : 0 < q) (hc : cc ≤ Fintype.card T) (hcg : Fintype.card (Option (Fin n)) * g ≤ cc)
    (hinc : 3 * ((Fintype.card T).choose (g+1) * (Fintype.card (Option (Fin n)) * Cinc)) < N^2)
    (hp : 3 * (Fintype.card T * Fintype.card T) < Fintype.card ((Option (Fin n)) → (Fin n → ZMod N)))
    (ht : 3 * ((((receivingPlaces L place).card + Fintype.card (InfinitePlace L)) * Fintype.card (FullGrid (Fin n) N)) *
      (Fintype.card T).choose cc) < q^cc)
    (accept : ↥(receivingPlaces L place) → (FullGrid (Fin n) N) → Prop) (arch : (InfinitePlace L) → (FullGrid (Fin n) N) → Prop)
    (ha₀ : ∀ v x, (univ.filter fun a : (Option (Fin n)) → (Fin n → ZMod N) => ¬ accept v (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
      Fintype.card ((Option (Fin n)) → (Fin n → ZMod N)))
    (hw : ∀ w x, (univ.filter fun a : (Option (Fin n)) → (Fin n → ZMod N) => ¬ arch w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
      Fintype.card ((Option (Fin n)) → (Fin n → ZMod N))),
    let incidence := (powersetCard (g+1) (univ : Finset T)).biUnion
      (fun K => incidenceSamples K (productLoci (loci K)))
    (∀ (l : InfinitePlace L) i, arch l i → rowHeight C Q label i l.embedding ≤
      (N:ℝ)^height) →
    (∀ (v : ↥(receivingPlaces L place)) i, accept v i →
        ∀ (hx : chartKeep C Q label i) j t,
        ‖algebraMap L (receiveField L p place ((receivingIndex L place).symm v))
          (sectionValue C.U (C.coord t) (gridBlock Q label i j).toMul.left
            (hx j))‖ ≤ (p:ℝ)^ee) →
    (∀ f ∉ incidence, Function.Injective f →
      ∃ (base₀ : FinitePlace L → ℝ) (cost : FinitePlace L → Option (Fin n) → Finset T → ℝ),
        (∀ y, 0 ≤ base₀ y) ∧ (∀ q, coefficientCost q base₀ (fun _ => 0) ≤ G₀*(1+Real.log N)) ∧
        (∀ y j (S : Finset T), S.card = g+1 → 0 ≤ cost y j S) ∧
        (∀ j (S : Finset T), S.card = g+1 → ∀ q : Finset (FinitePlace L),
          ∑ y ∈ q, cost y j S / Module.finrank ℚ L ≤ G) ∧
        ∀ y ∉ receivingPlaces L place, ∀ (x : FullGrid (Fin n) N) (j : Option (Fin n)) (S : Finset T),
          S.card = g+1 → ∃ i ∈ S,
          let z := x + gridTorsionEmbed (Fin n) N (f i)
          ∀ (h : chartKeep C Q label z) t,
            y (sectionValue C.U (C.coord t) (gridBlock Q label z j).toMul.left (h j)) ≤
              Real.exp (base₀ y + cost y j S)) →
    ∀ (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l),
      let τ := (conjugateEmbedding K L Ω 1).toRingHom
      ∀ {F : Type} [Fintype F] (S : Finset (Fin l → ℕ)) (_ : ∀ f ∈ S, (∑ l, f l) ≤ (scale j * ⌈R⌉₊^(k+65)))
        (imagRoot : K) (_ : τ (algebraMap K L imagRoot) = Complex.I)
        (forms : F → Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ)
        (m : F → Option (Fin n) → Fin n → ℤ) (a₀ : F → ℤ) (δ : F → ℂ),
        (∀ w j y, forms w j (periodMatrix period t *ᵥ y) =
          2 * Real.pi * Complex.I * ∑ k, (m w j k : ℂ) * y k) →
        (∀ w, forms w none (t mark) = 2 * Real.pi * Complex.I * a₀ w + δ w) →
        (∀ w j k, ‖(m w j k : ℂ)‖ ≤ L₀) → (∀ w, ‖δ w‖ ≤ L₀) →
    Fintype.card ((FullGrid (Fin n) N) × ↥S) ≤ 2^auxU k (scale j) →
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
    power budget z p ee height k cc _ Z G G₀ hH hC hd hG hG₀
    hscale hd₀ hF hC₀ hC₁ hC₂ hP hQ₀ hb₀ hM₁ hb hw hc h₂ h₁ t g
  have hA : 0 ≤ ((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) := by
    have := Real.log_nonneg hQ₀
    positivity
  filter_upwards [globalScaledLargeBound C params good period mark D₀ d P Q₀ u H a b₀ m₀ M₁ c a₂ a₁
    C₀ C₁ C₂ scale aux 0 F₀ l b w₀ d₀ v (k+20) hscale le_rfl (Or.inr (by omega)) hF hC₀ hC₁ hC₂ hP hQ₀
    hb₀ hM₁ hb hw hc h₂ h₁,
    letterGridWordsPowerRate (ρ := ρ) hscale n ((n+1)*(D₀+d+2)+2) w₀ a b₀ m₀ v power budget d₀ g z p ee
      height k cc (by omega) hd hb₀ hH hM₁ hA (zero_le_one.trans hF) Z G G₀ hG hG₀,
    (smooth_top.comp hscale.m_top).eventually (eventually_ge_atTop 1)] with j hj hgrid hR
  intro R L₀ M eta W r N L Ω _ _ _ _ _ _ _ _ _ _ Q label hi ho hf bad hlevel
    place _ _ hn T _ _ _ fw hdisc hsz Cinc hN hg hA₀ loci hbad q hq hcc hcg hinc hp ht
    accept arch ha₀ hwa incidence hheight hrecv cert i e τ F _ S hS imagRoot himag forms m a₀ δ
    hper hmark hm hδ hdim Y _ _ idx b'
  have hr : 0 < r := by unfold r; have : 1 ≤ R := hR; positivity
  have hr' : r ≤ 1 := by unfold r; rw [one_div]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hR)
  obtain ⟨I,weight,_,_,hmax,_,_,_,coords,hdir,hz,h0,htube,hfam⟩ :=
    hj (Ω := Ω) Q label hi ho hf bad hlevel hr hr' i e
  obtain ⟨raw,hraw,henv,hbound⟩ :=
    hfam ((scale j * ⌈R⌉₊^(k+65))) le_rfl S hS (Equiv.refl _) imagRoot himag forms m a₀ δ hper hmark hm hδ
  obtain ⟨U,hU,hrates,hwords⟩ := hgrid C Q label place hn fw hdisc hsz hN hg hA₀ loci hbad q hq hcc hcg hinc hp ht
    accept arch ha₀ hwa S (algebraMap K L imagRoot) _ coords raw (fun w => (hraw w).1.forget)
    henv I hmax hdim (fun w i j r => (hraw w).2.1 (i,j) (i,r)) δ hδ hheight (fun w ψ i j r => hbound w ψ (i,j) (i,r)) hrecv cert
  refine ⟨fun w => (raw w).submatrix idx idx,?_,?_,U.submatrix idx idx,?_⟩
  · intro w
    exact ⟨_,_,le_rfl,fun x ψ => rowGridRadius_pos C Q label x ψ r M₁ m₀ hr hM₁,
      coords,hdir,hz,h0,htube,reorderPresentation idx (hraw w).1⟩
  · intro w σ
    exact shiftOrder idx _ (raw w) _ ((hraw w).2.2 σ)
  · obtain ⟨hr,hw⟩ := letterReindexOption (k := k) idx U raw hU hwords
    exact ⟨hr,letterRates_reindex idx U raw hrates,hw⟩

end Q484.PositiveSection

