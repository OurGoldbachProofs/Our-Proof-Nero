import Q484.MovingCompare.OrbitBoxStage
import Q484.Upper.BoxResolution
namespace Q484.Upper
open Q484.Tensor Q484.Compression Q484.Quant Q484.Smooth Q484.Spectral Q484.Readout
open Q484.MovingCompare Q484.Scales Q484.Criterion Q484.Corners Filter
open scoped Classical
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

theorem boxResolvedOrbit {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) (j dim : ℕ)
    (C c z : ℝ) (hz : 0 ≤ z) :
    ∀ᶠ i in atTop, ∀ n₀ : ℕ, 0 < n₀ → n₀ ≤ dim →
    let M := seq i
    let R := smoothR M
    let A := auxU j M
    ∀ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {m s : ℕ}
    {β G ι : Type} [Fintype β] [DecidableEq β] [Nonempty β]
    [Group G] [Fintype G] [DecidableEq G] [Fintype ι]
    {k J J₀ d N b : ℕ} [NeZero N]
    (Sg : AddSubgroup (ι → ZMod N))
    (A' : Matrix ι (Fin n₀) ℤ) (enum : Fin b ≃ ι)
    (P₀ : (↥(allSelections (Fin j) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (a₀ : ℝ),
    let d₀ := (Sg ⊔ (ColumnMap N A').range).index
    let D := Fin (Nat.card (Sg ⧸ ((Sg ⊓ (ColumnMap N A').range).comap Sg.subtype)))
    let κ := ↥(allSelections (Fin j) (β × Fin d))
    let P₁ := ↥((fullSelectionIndices (Fin j) (β × Fin d))ᶜ)
    let W₀ := (Fin j × β → JetIndex d J₀)
    let W := (P₁ → ZMod N) × W₀
    let full := collapsedFull P₁ (Fin j → β)
    let X := Subtype P₀ × ((RetainedBox full M J × (Fin j × β → G)) × W₀)
    let Ξ := (Fin (m*s) × Bool) × ((Fin j → ℤ) ⊕ Finset (Fin j))
    let v := fun t y => A' (enum y) t
    let q := sideMultiplier (fun j => ‖v j‖) (deg i) (2*a₀*j) (1/2)
    ∀ (hd₀ : 0 < d₀)
    (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K) (x : ℝ)
    (Z : Ξ → Matrix X X K) (digits : Fin (m*s) × Bool → ℤ → List Ξ)
    (ha : ∀ t z, ∀ a ∈ digits t z, ∃ l, boundedLetter M l ∧ (t,l) = a)
    {exponent precision : ℝ}
    (hM : 4 ≤ M) (hf : full.card ≤ M)
    (hx : 0 < Fintype.card X) (hX : Fintype.card X ≤ 2^(M^4))
    (he₀ : 3*z+4 ≤ exponent)
    (hp : 16*((M:ℝ)*R^exponent) ≤ precision)
    (res : BoxResolution (k := k) (m := M) (J := J) (J₀ := J₀) (G := G)
      Sg P₀ (orbitEmbedding τ g).toRingHom ((2:ℝ)^(-3*precision)) Z A' enum (deg i) a₀ C z R)
    (corr : Matrix X X K) {cap power : ℕ} {B₁ : ℝ} (hpower : 3 ≤ power)
    (hR : 4 ≤ R) (hpos : 0 ≤ B₁)
    (hcorr : ((1-corr).rank:ℝ)*R^power ≤ Fintype.card X*B₁)
    {H₀ : ℕ} (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H₀)
    {a stage rank : ℕ}
    (hlen : ∀ t z, (digits t z).length ≤ j*(3*2^j)),
    N = M^j →
    (Fintype.card κ : ℝ) ≤ R^c →
    2 ≤ A → full.card ≤ A → 1 + n₀ ≤ A^500 →
    (∀ t, v t ≠ 0) → 0 ≤ 2*a₀ →
    (deg i : ℝ)^((1/2:ℝ) + 2*a₀*j*(n₀ : ℝ)) * (∏ j, ‖v j‖) ≤ (d₀ : ℝ) →
    (Fintype.card D : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
    (Fintype.card W : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) * R ^ z) →
    (Fintype.card κ : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
    (∀ U : Fin j → ℕ, (∀ t, (U t : ℝ) ≤ (M : ℝ) * (deg i : ℝ)^(2*a₀) * R^C) →
      ((∏ t, U t : ℕ) : ℝ) ≤ (2 : ℝ) ^ (R ^ z)) →
    (N : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
    (full.card : ℝ) ≤ (M : ℝ) * R ^ z →
    ((fullᶜ).card : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
    (k : ℝ) ≤ R ^ z →
    (J : ℝ) ≤ (M : ℝ) * R ^ z →
    let budget := (M:ℝ)*R^exponent
    let height := precision + 3*(M:ℝ)^10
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

  filter_upwards [eventual_orbit_box_stage scale j dim (η := 1/2) (by norm_num) C c z hz] with i sc
  intro n₀ hn hd M R A K F _ _ _ _ _ _ m s β G ι _ _ _ _ _ _ _ k J J₀ d N b _ Sg A' enum P₀ _ _ a₀
  intro d₀ D κ P₁ W₀ W full X Ξ v q hd₀ τ g x Z digits ha exponent precision hM hf hx hX he₀ hp res
  intro corr cap power B₁ hpower hR hpos hcorr H₀ idx a stage rank hlen hN hk hA hfu hdim hnz ha₀ hprod
  intro hD hW hκ hB hN' hf' hg hk' hJ
  obtain ⟨q₀,hq₀,u,r,U,V,P,hq,hU,hV,hu,hv,hP,hproper,hscalar,hP',hb,he,ha₁,hb₁,hleft,hsplit,hr⟩ := res
  change q₀ = q at hq
  subst q₀
  letI := hq₀
  exact sc n₀ hn hd (m := m) (s := s) (z := z) (exponent := exponent)
    (precision := precision) (cap := cap) (a := a) (stage := stage) (rank := rank)
    u hd₀ τ g x Z digits (fun t l => (t,l)) ha hM hf hb he ha₁ hb₁ hx hX hz he₀ he₀ hp r
    (fun t l hl => by cases l <;> exact hsplit t _ hl)
    corr hpower hR hpos hr hcorr idx hlen U V (2*a₀) v hU hV hN rfl hu hk hv hA hfu hdim hnz ha₀ hprod
    P hP hproper hscalar hD hW hκ (hB U hu) hN' hP' hf' hg hk' hJ hleft
end Q484.Upper

