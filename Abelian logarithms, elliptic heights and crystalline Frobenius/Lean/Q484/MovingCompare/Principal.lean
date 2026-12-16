import Q484.MovingCompare.GroupSize
import Q484.MovingCompare.CorrectedRank
import Q484.MovingCompare.VaryingStream
open scoped NumberField
namespace Q484.MovingCompare
open Filter Q484.Smooth Q484.Tensor Q484.Scales Q484.Compression Q484.Readout
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6200000 in
theorem eventual_principal {M D₀ : ℕ → ℕ} (scale : PaperScale M D₀) {k : ℕ} (hk : 2 ≤ k) (d c exponent : ℕ) (model : ℝ) :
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
    (rest : Fin (n*s) × Bool → W → (Fin k → κ) → (↥full → Λ) → ℂ × (σ → ℂ))
    (b : Fin (n*s) × Bool → W → Fin k → κ → ℂ)
    (f : (Fin n → Fin N) ↪ F)
    (A : Matrix (↥full → Fin m × Λ) F ℂ) (D : Matrix F (↥full → Fin m × Λ) ℂ)
    (hda : D * A = 1)
    (hA : ∀ y i, A y (f i) = ∏ r : ↥full, Complex.exp (2 * Real.pi * Complex.I *
      (∑ p, ((i p).val : ZMod N) * v r (y r).2 p).val / N) *
      characterJet m (∑ p, ((i p).val : ℂ) * H₀ r p) (y r).1)
    (U V : Fin (n*s) × Bool → Matrix (Fin H) (Fin H) ℂ) (huv : ∀ t, U t * V t = 1) (hvu : ∀ t, V t * U t = 1)
    (τ : K →+* ℂ) (r : ℕ) (B δ : ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    {Ξ : Type} (Z : Ξ → Matrix I I K) (corr : Matrix I I K)
    (encode : Fin (n*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (ε : ℝ)

    (hε : (Fintype.card I : ℝ)^(k * (3 * 2^k)) * (k * (3 * 2^k) + 1 : ℕ) *
            (B + δ)^(k * (3 * 2^k)) * δ ≤ ε),
    let window := fun (t : Fin (n*s) × Bool) (u : ℤ) => |u| ≤ (2 : ℤ)^waveBit t * ⌊x^3/2⌋₊
    let ρ := (Fintype.card I : ℝ) / smoothR m^10
    let X := (RetainedBox full m J × (↥full → Λ)) × W
    let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m J Λ) W) idx
    let C := fun t => passiveTransport e e₀ (U t)
    let R := fun t => passiveTransport e₀ e (V t)
    let q := fun t : Fin (n*s) × Bool =>
      coordinatePhase (gridCoefficient full key v H₀ (rest t)) (b t) (key (gridActive t))
    let P := fun t l => C t * selectionAlphabet N Finset.univ (q t) (spectatorAction W (labelAction full m J)) l * R t
    n = d^k*full.card → m * Fintype.card Λ = N^(d^k) → 0 < Fintype.card I →
    (r:ℝ) * smoothR m^31 ≤ Fintype.card I * model →
    ((1-corr).rank:ℝ) * smoothR m^31 ≤ Fintype.card I * (2 * (c:ℝ)) →
    ∀ (rawBits T : ℕ) (aMax Hbudget : ℝ),
    (rawBits:ℝ) ≤ m*smoothR m^(exponent+101) →
    (T:ℝ) ≤ 4*smoothR m^62 → Fintype.card I ≤ 2^auxU k m →
    0 ≤ aMax → aMax ≤ m*smoothR m^(exponent+101) → Hbudget ≤ m*smoothR m^(exponent+101) →
    let budget := (m:ℝ)*smoothR m^((exponent+130:ℕ):ℝ)
    let extra := ((c + T*c + (T*c+1) : ℕ) : ℝ)
    let height := (rawBits + Hbudget + Real.log ((T.factorial : ℝ) ^ c) / Real.log 2 + extra) * Real.log 2
    (∀ {n l length : ℕ} {x budget bound : ℝ} (digits : Fin (n*l) × Bool → ℤ → List Ξ),
        (∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ → (digits t z).length ≤ length) →
        ((Fintype.card I : ℝ) * ((2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) + 1)^length ≤ bound →
        (length : ℝ) * height ≤ budget * Real.log 2 →
        Nonempty (WordSize (n := n) (l := l) x (fun a => Z a * corr) digits budget bound)) →

    (∀ t l, boundedLetter m l → ∀ i j, ‖P t l i j‖ ≤ B) →
    (∀ t l, boundedLetter m l → ∃ L E : Matrix I I ℂ,
      (Z (encode t l)).map τ = P t l + L + E ∧ L.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ δ) →
    ∃ digits : Fin (n*s) × Bool → ℤ → List Ξ, ∃ E : Fin (n*s) × Bool → ℤ → Matrix I I ℂ,
      (∀ t u, window t u → ((distinguishedLift e (fullWaveTerm f A D t u) - E t u).rank : ℝ) ≤ ρ) ∧
      (∀ t u, window t u → ∀ i j, ‖E t u i j - τ (((digits t u).map (fun a => Z a * corr)).prod i j)‖ ≤ ε) ∧
      (∀ t u, (digits t u).length ≤ k * (3 * 2^k)) ∧
      (∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m l ∧ encode t l = a) ∧
      Nonempty (WordSize (n := n) (l := s) x (fun a => Z a * corr) digits budget ((2:ℝ)^budget)) := by
  filter_upwards [eventual_varying_stream scale hk d, eventual_group_size scale k c exponent,
    eventual_corrected_rank scale model (2 * (c:ℝ))] with i hv hs hr
  intro m N s x H n J nz σ Λ F K I κ _ _ _ _ W _ _ _ _ _ _ _ _ _ _
  intro full idx e key v H₀ rest b f A D hda hA U V huv hvu τ r B δ hB hδ Ξ Z corr encode ε hε window
  dsimp only
  intro hn hm hi hrank hcorr rawBits T aMax Hbudget hb ht hd ha ha' hh hwords hP hsplit
  obtain ⟨digits,E,hE,he,hlen,hmem⟩ := hv W full idx e key v H₀ rest b f A D hda hA U V huv hvu
    τ r B δ hB hδ Z corr encode ε hε hn hm hi (hr _ _ _ hi hrank hcorr) hP hsplit
  exact ⟨digits,E,hE,he,hlen,hmem,hs rawBits hb (fun a => Z a * corr) T aMax Hbudget ht hd
    ha ha' hh hwords x digits hlen⟩

end Q484.MovingCompare
