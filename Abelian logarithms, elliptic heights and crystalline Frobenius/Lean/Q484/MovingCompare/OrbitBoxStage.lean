import Q484.MovingCompare.OrbitTiledBox
import Q484.MovingCompare.OrbitBoxCosts
namespace Q484.MovingCompare
open Q484.Upper Q484.Tensor Q484.Compression Q484.Quant Q484.Smooth Q484.Spectral Q484.Readout
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

open Q484.Scales Filter

theorem eventual_orbit_box_stage {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) (j dim : ℕ)
    {η : ℝ} (hη : 0 < η) (C c z₁ : ℝ) (hz₁ : 0 ≤ z₁) :
    ∀ᶠ i in atTop, ∀ n₀ : ℕ, 0 < n₀ → n₀ ≤ dim →
    let M := seq i
    let R := smoothR M
    let A := auxU j M
    ∀ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {m s : ℕ}
    {X : Type} [Fintype X] [DecidableEq X]

    {Ξ σ D κ W : Type}
    [Fintype σ] [DecidableEq σ] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W]
    {k J d₀ N : ℕ} [NeZero N] {full : Finset σ}
    {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]
    (u : BoxInputs Ξ X D κ W k M J d₀ N full q) (hd₀ : 0 < d₀)
    (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K) (x : ℝ)
    (Z : Ξ → Matrix X X K) (digits : Fin (m*s) × Bool → ℤ → List Ξ)
    (encode : Fin (m*s) × Bool → ((Fin j → ℤ) ⊕ Finset (Fin j)) → Ξ)
    (ha : ∀ t z, ∀ a ∈ digits t z, ∃ l, boundedLetter M l ∧ encode t l = a)
    {exponent precision z : ℝ}
    (hM : 4 ≤ M) (hf : full.card ≤ M)
    (hb : u.L₀ ≤ 2^(M^4)) (he : (2:ℝ)^(-(M:ℝ)^4)/3 ≤ u.ε)
    (ha₁ : u.a₁ ≤ 2^(M^4)) (hb₁ : u.b₁ ≤ 2^(M^4))
    (hx : 0 < Fintype.card X) (hX : Fintype.card X ≤ 2^(M^4))
    (hz : 0 ≤ z) (he₀ : 3*z+4 ≤ exponent) (he₁ : 3*z₁+4 ≤ exponent)
    (hp : 16*((M:ℝ)*R^exponent) ≤ precision)
    (r : ℕ)
    (hsplit : ∀ t l, boundedLetter M l → let a := encode t l
      ∃ L E : Matrix X X ℂ, (Z a).map (orbitEmbedding τ g) = u.U₀ a + L + E ∧
      L.rank ≤ r ∧ (∀ j y, ‖u.U₀ a j y‖ ≤ (2:ℝ)^((M:ℝ)*R^(2*(z+1)+1))) ∧ ∀ j y, ‖E j y‖ ≤ (2:ℝ)^(-3*precision) + (2:ℝ)^(-3*precision))
    (corr : Matrix X X K) {cap power : ℕ} {B₁ : ℝ} (hpower : 3 ≤ power)
    (hR : 4 ≤ R) (hpos : 0 ≤ B₁)
    (hr : (r:ℝ)*R^3 ≤ Fintype.card X)
    (hcorr : ((1-corr).rank:ℝ)*R^power ≤ Fintype.card X*B₁)
    {H₀ : ℕ} (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H₀)
    {a stage rank : ℕ}
    (hlen : ∀ t z, (digits t z).length ≤ j*(3*2^j))
        (U : Fin j → ℕ) (V : ↥full → Fin n₀ → ℕ)
        (a₀ : ℝ) {b : ℕ} (v : Fin n₀ → Fin b → ℤ),
        (∀ l s r w e, (u.x l s r w e).natAbs ≤ ∏ t, U t) →
        (∀ w e j t, (u.Δ w e j t).natAbs ≤ V j t) →
        N = M^j → q = sideMultiplier (fun j => ‖v j‖) (deg i) (a₀*j) η →
        (∀ t, (U t : ℝ) ≤ (M : ℝ) * (deg i : ℝ)^a₀ * R^C) →
        (Fintype.card κ : ℝ) ≤ R^c →
        (∀ j t, (V j t : ℝ) ≤ ‖v t‖) →
        2 ≤ A → full.card ≤ A → 1 + n₀ ≤ A^500 →
        (∀ t, v t ≠ 0) → 0 ≤ a₀ →
        (deg i : ℝ)^(η + a₀*j*(n₀ : ℝ)) * (∏ j, ‖v j‖) ≤ (d₀ : ℝ) →
        ∀ P : ℝ, 0 ≤ P →
        (∀ w e j, j ∈ fullᶜ → ‖u.proper w e j‖ ≤ P) →
        (∀ w e p, (u.scalar w e p).re = 0) →
        (Fintype.card D : ℝ) ≤ (2 : ℝ) ^ (R ^ z₁) →
        (Fintype.card W : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) * R ^ z₁) →
        (Fintype.card κ : ℝ) ≤ (2 : ℝ) ^ (R ^ z₁) →
        ((∏ t, U t : ℕ) : ℝ) ≤ (2 : ℝ) ^ (R ^ z₁) →
        (N : ℝ) ≤ (2 : ℝ) ^ (R ^ z₁) →
        P ≤ (2 : ℝ) ^ (R ^ z₁) →
        (full.card : ℝ) ≤ (M : ℝ) * R ^ z₁ →
        ((fullᶜ).card : ℝ) ≤ (2 : ℝ) ^ (R ^ z₁) →
        (k : ℝ) ≤ R ^ z₁ →
        (J : ℝ) ≤ (M : ℝ) * R ^ z₁ →
        (∀ ξ L, u.letter ξ = .inl L → ∀ i' j, ‖L i' j‖ ≤ (2 : ℝ) ^ ((M : ℝ) * R ^ z₁)) →

    let budget := (M:ℝ)*R^exponent
    let height := precision + 3*(M:ℝ)^10
    let A := (↥full → AddChar (faceBox (fun i => N*q i)) ℂ) × (↥full → D)
    let I := ↥full → Fin (tileRows d₀ (∏ i, q i))
    let H := JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))
    let pad := (Nat.card D*N^n₀*(∏ i,q i))^full.card * tileRows d₀ (∏ i,q i)^full.card * H₀ - Fintype.card X
    (∀ {Ω : Type} (word : List Ω) (model size : Ω → ℕ),
      (∀ a ∈ word, (model a:ℝ)*R^3 ≤ Fintype.card X*(1+B₁)) →
      (∀ a ∈ word, (size a:ℝ)*R^3 ≤ Fintype.card X*(1+B₁)) →
      (word.length:ℝ) ≤ ((j*(3*2^j):ℕ):ℝ)*R →
      (word.map model).sum ≤ cap ∧ ((if word.isEmpty then pad else 0)+(word.map size).sum) ≤ cap) →
    LetterVolume (m*s) a stage ((Nat.card D*N^n₀*(∏ i,q i))^full.card)
      (tileRows d₀ (∏ i,q i)^full.card) H₀ (rank + (waveIndices x).card * (cap+cap)) →
    ∃ v : OrbitLetters τ g x (fun a => Z a * corr) digits,
      0 ≤ v.U ∧ v.U ≤ 2^(height/3) ∧ 0 ≤ v.V ∧ v.V ≤ 2^(height/3) ∧
      0 ≤ v.matrixSize ∧ v.matrixSize ≤ 2^budget ∧ v.digitSize ≤ 2^budget ∧
      v.digitError ≤ 2^(-(7/4:ℝ)*precision) ∧
      (∀ t z, ((digits t z).map fun a => (v.error a).rank).sum ≤ cap ∧
        (if (digits t z).isEmpty then Fintype.card ((v.H × v.A) × v.I) - Fintype.card X else 0) +
          ((digits t z).map v.cost).sum ≤ cap) ∧
      LetterVolume (m*s) a stage (Fintype.card v.A) (Fintype.card v.I)
        (Fintype.card v.H) (rank + (waveIndices x).card * (cap+cap)) := by
  filter_upwards [orbit_box_costs scale j dim hη C c z₁ hz₁] with i sc
  intro n₀ hn hd M R A K F _ _ _ _ _ _ m s X _ _ Ξ σ D κ W _ _ _ _ _ _ _ _
  intro k J d₀ N _ full q _ u hd₀ τ g x Z digits encode ha exponent precision z hM hf hb he
  intro ha₁ hb₁ hx hX hz he₀ he₁ hp r hsplit corr cap power B₁ hpower hR hpos hr hcorr H₀ idx
  intro a stage rank hlen U V a₀ b v hU hV hN hq hu hk hv hA hfu hdim hnz ha₀ hprod P hP
  intro hproper hscalar hD hW hκ hB hN' hP' hf' hg hk' hJ hleft
  obtain ⟨hblock,hcost⟩ := sc n₀ hn hd σ Ξ X D κ W k M J d₀ N full q u U V a₀ v
    hU hV hN hq hu hk hv hA hfu hdim hnz ha₀ hprod P hP hproper hscalar hD hW hκ hB
    hN' hP' hf' hg hk' hJ hleft
  exact orbit_tiled_box (a := a) (stage := stage) (rank := rank) (cap := cap) u hd₀ τ g x Z
    digits encode ha hM hf hb he ha₁ hb₁ hx hX hz hz₁ he₀ he₁ hp r hsplit
    (fun t l _ => hblock (encode t l)) (fun t l _ => hcost (encode t l)) corr hpower hR hpos hr hcorr idx hlen

end Q484.MovingCompare

