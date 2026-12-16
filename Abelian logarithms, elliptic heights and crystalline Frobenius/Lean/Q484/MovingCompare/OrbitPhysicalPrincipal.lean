import Q484.MovingCompare.OrbitPrimaryScale
import Q484.MovingCompare.OrbitPrincipal29
import Q484.MovingCompare.OrbitCorrectedRank29
import Q484.MovingCompare.VaryingStream
open scoped NumberField
namespace Q484.MovingCompare
open Filter Q484.Smooth Q484.Tensor Q484.Scales Q484.Compression Q484.Readout
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6200000 in
theorem eventual_physical_principal {M D₀ : ℕ → ℕ} (scale : PaperScale M D₀) {k : ℕ} (hk : 2 ≤ k) (d c exponent : ℕ) (model : ℝ) {d₀ : ℕ} (hd₀ : 1 ≤ d₀) :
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
    {Ξ : Type} (Z : Ξ → Matrix I I K) 
    (encode : Fin (n*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (E₀ : ℕ)

    (hdim : Fintype.card I ≤ 2^(auxU k m/2))
    (he₀ : (E₀:ℝ) ≤ (m:ℝ)*smoothR m^d₀)
    (hB₀ : B+1 ≤ 2^((m:ℝ)*smoothR m^d₀))
    (hδ₀ : δ ≤ (1/2:ℝ)^(⌈precision 0 m (D₀ i) * smoothR m ^ ((d₀+2:ℕ):ℝ)⌉₊/8)),
    let ε := 1 / (2:ℝ)^(gridP (auxU k m) E₀ + auxU k m + 2)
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
    (r:ℝ) * smoothR m^19 ≤ Fintype.card I * model →
    let budget := (m:ℝ)*smoothR m^((exponent+135:ℕ):ℝ)
    (∃ corr : Matrix I I K,
      ((1-corr).rank:ℝ) * smoothR m^29 ≤ Fintype.card I * (8 * (c:ℝ)) ∧
      ∀ {n' l' : ℕ} (x' : ℝ) (digits : Fin (n'*l') × Bool → ℤ → List Ξ),
        (∀ t z, (digits t z).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n') (l := l') x' (fun a => Z a * corr) digits budget ((2:ℝ)^budget))) →
    (∀ t l, boundedLetter m l → ∀ i j, ‖P t l i j‖ ≤ B) →
    (∀ t l, boundedLetter m l → ∃ L E : Matrix I I ℂ,
      (Z (encode t l)).map τ = P t l + L + E ∧ L.rank ≤ r ∧ ∀ i j, ‖E i j‖ ≤ δ) →
    ∃ corr : Matrix I I K, ((1-corr).rank:ℝ) * smoothR m^29 ≤ Fintype.card I * (8 * (c:ℝ)) ∧
    ∃ digits : Fin (n*s) × Bool → ℤ → List Ξ, ∃ E : Fin (n*s) × Bool → ℤ → Matrix I I ℂ,
      (∀ t u, window t u → ((distinguishedLift e (fullWaveTerm f A D t u) - E t u).rank : ℝ) ≤ ρ) ∧
      (∀ t u, window t u → ∀ i j, ‖E t u i j - τ (((digits t u).map (fun a => Z a * corr)).prod i j)‖ ≤ ε) ∧
      (∀ t u, (digits t u).length ≤ k * (3 * 2^k)) ∧
      (∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m l ∧ encode t l = a) ∧
      Nonempty (WordSize (n := n) (l := s) x (fun a => Z a * corr) digits budget ((2:ℝ)^budget)) := by
  filter_upwards [eventual_sampled_principal29 scale hk d c exponent model,
    eventual_orbit_primary scale (by omega : 0 < k) hd₀] with i h hp
  intro m N s x H n J nz σ Λ F K I κ _ _ _ _ W _ _ _ _ _ _ _ _ _ _
  intro full idx e key v H₀ rest b f A D hda hA U V huv hvu τ r B δ hB hδ Ξ Z encode E₀ hdim he₀ hB₀ hδ₀
  obtain ⟨_,_,_,_,hε⟩ := hp hdim he₀ hB hB₀
  exact h W full idx e key v H₀ rest b f A D hda hA U V huv hvu τ r B δ hB hδ Z encode
    (1 / (2:ℝ)^(gridP (auxU k m) E₀ + auxU k m + 2)) (by
      refine le_trans ?_ hε
      gcongr)

end Q484.MovingCompare
