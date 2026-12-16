import Q484.MovingCompare.PhysicalStream
import Q484.MovingCompare.StreamSize
import Q484.MovingCompare.StreamCap
open scoped NumberField
namespace Q484.MovingCompare
open Filter Q484.Smooth Q484.Tensor Q484.Scales Q484.Compression Q484.Readout
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6200000 in
theorem eventual_stream_data {M D₀ : ℕ → ℕ} (scale : PaperScale M D₀) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ i in atTop,
    let m := M i
    let N := m ^ k
    let s := gridS k m
    let x := gridY m
    ∀ {H n J : ℕ} [NeZero N] {σ Λ F K I κ : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] (W : Type) [Fintype W] [DecidableEq W]
    [Fintype σ] [DecidableEq σ] [Fintype Λ] [DecidableEq Λ]
    [Fintype F] [DecidableEq F] [Field K] [NumberField K]
    (full : Finset σ) (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J)) ≃ Fin H)
    (e : I ≃ Fin H × (↥full → Fin m × Λ))
    (key : Fin n ↪ (Fin k → κ))
    (v : ↥full → Λ → Fin n → ZMod N) (H₀ : ↥full → Fin n → ℂ)
    (rest : W → (Fin k → κ) → (↥full → Λ) → ℂ × (σ → ℂ))
    (b : W → Fin k → κ → ℂ)
    (f : (Fin n → Fin N) ↪ F)
    (A : Matrix (↥full → Fin m × Λ) F ℂ) (D : Matrix F (↥full → Fin m × Λ) ℂ)
    (hda : D * A = 1)
    (hA : ∀ y i, A y (f i) = ∏ r : ↥full, Complex.exp (2 * Real.pi * Complex.I *
      (∑ p, ((i p).val : ZMod N) * v r (y r).2 p).val / N) *
      characterJet m (∑ p, ((i p).val : ℂ) * H₀ r p) (y r).1)
    (U V : Fin (n*s) × Bool → Matrix (Fin H) (Fin H) ℂ) (huv : ∀ t, U t * V t = 1) (hvu : ∀ t, V t * U t = 1)
    (τ : K →+* ℂ) (r : ℕ) (B δ : ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    {Ξ : Type} (Z : Ξ → Matrix I I K)
    (encode : Fin (n*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (ρ ε : ℝ)

    (hε : (Fintype.card I : ℝ)^(k * (3 * 2^k)) * (k * (3 * 2^k) + 1 : ℕ) *
            (B + δ)^(k * (3 * 2^k)) * δ ≤ ε),
    let window := fun (t : Fin (n*s) × Bool) (u : ℤ) => |u| ≤ (2 : ℤ)^waveBit t * ⌊x^3/2⌋₊
    let X := (RetainedBox full m J × (↥full → Λ)) × W
    let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m J Λ) W) idx
    let C := fun t => passiveTransport e e₀ (U t)
    let R := fun t => passiveTransport e₀ e (V t)
    let q := fun t : Fin (n*s) × Bool =>
      coordinatePhase (gridCoefficient full key v H₀ rest) b (key (gridActive t))
    let P := fun t l => C t * selectionAlphabet N Finset.univ (q t) (spectatorAction W (labelAction full m J)) l * R t
    let loss := fun u : ℤ =>
          H * (Fintype.card (Fin n → Fin N) * u.natAbs +
            (Fintype.card (↥full → Fin m × Λ) - Fintype.card (Fin n → Fin N)) * N) +
          k * (Fintype.card (X × (Fin k → Fin N)) * (2^k * (k*m))) +
            k * (3 * 2^k) * r * N
    (∀ t u, window t u → (loss u : ℝ) ≤ ρ * N) →
    (∀ t l, boundedLetter m l → ∀ i j, ‖P t l i j‖ ≤ B) →
    (∀ t l, boundedLetter m l → ∃ L E : Matrix I I ℂ,
      (Z (encode t l)).map τ = P t l + L + E ∧ L.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ δ) →
    ∀ (J₀ : Ideal (𝓞 K)), J₀ ≠ ⊥ → ∀ size W₀ B₀ : ℝ, 0 ≤ size →
    (∀ t z, boundedLetter m z → ∀ i j, IdealClears J₀ (Z (encode t z) i j)) →
    (∀ t z, boundedLetter m z → ∀ (ψ : K →+* ℂ) i j, ‖ψ (Z (encode t z) i j)‖ ≤ size) →
    ((Fintype.card I : ℝ) * size + 1)^(k*(3*2^k)) ≤ B₀ →
    ((k*(3*2^k):ℕ):ℝ) * normalizedLogNorm J₀ ≤ W₀ * Real.log 2 →
    ∃ digits : Fin (n*s) × Bool → ℤ → List Ξ, ∃ E : Fin (n*s) × Bool → ℤ → Matrix I I ℂ,
      (∀ t u, window t u → ((distinguishedLift e (fullWaveTerm f A D t u) - E t u).rank : ℝ) ≤ ρ) ∧
      (∀ t u, window t u → ∀ i j, ‖E t u i j - τ (((digits t u).map Z).prod i j)‖ ≤ ε) ∧
      (∀ t u, (digits t u).length ≤ k * (3 * 2^k)) ∧
      (∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m l ∧ encode t l = a) ∧
      Nonempty (WordSize (n := n) (l := s) x Z digits W₀ B₀) ∧
      ∀ (dim cap pad : ℕ) (B₁ : ℝ),
      (∀ {Ω : Type} (word : List Ω) (model cost : Ω → ℕ),
        (∀ a ∈ word, (model a:ℝ) * smoothR m^31 ≤ dim * B₁) →
        (∀ a ∈ word, (cost a:ℝ) * smoothR m^31 ≤ dim * B₁) →
        (word.length:ℝ) ≤ ((k*(3*2^k):ℕ):ℝ) * smoothR m →
        (word.map model).sum ≤ cap ∧ ((if word.isEmpty then pad else 0) + (word.map cost).sum) ≤ cap) →
      ∀ model cost : Ξ → ℕ,
      (∀ t a, boundedLetter m a → (model (encode t a):ℝ) * smoothR m^31 ≤ dim * B₁) →
      (∀ t a, boundedLetter m a → (cost (encode t a):ℝ) * smoothR m^31 ≤ dim * B₁) →
      ∀ t u, ((digits t u).map model).sum ≤ cap ∧
        ((if (digits t u).isEmpty then pad else 0) + ((digits t u).map cost).sum) ≤ cap := by
  filter_upwards [eventual_physical_stream scale hk,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i hw hr
  intro m N s x H n J nz σ Λ F K I κ _ _ _ _ W _ _ _ _ _ _ _ _ _ _
  intro full idx e key v H₀ rest b f A D hda hA U V huv hvu τ r B δ hB hδ Ξ Z encode ρ ε hε window
  intro X e₀ C R q P loss hR hp hsplit J₀ hJ size W₀ B₀ hs hden hall hsize hlog
  obtain ⟨digits,E,hE,he,hl,ha,_⟩ := hw W full idx e key v H₀ rest b f A D hda hA U V huv hvu
    τ r B δ hB hδ Z encode ρ ε hε hR hp hsplit
  refine ⟨digits,E,hE,he,hl,ha,⟨stream_size Z encode digits hl ha J₀ hJ size hs hden hall hsize hlog⟩,?_⟩
  intro dim cap pad B₁ hcap model cost hm hc
  exact stream_cap hr hcap encode digits hl ha model cost hm hc

end Q484.MovingCompare
