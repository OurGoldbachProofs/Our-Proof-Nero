import Q484.MovingCompare.RankFamily
import Q484.MovingCompare.OrbitWaveScale
import Q484.MovingCompare.OrbitPhysicalPrincipal
import Q484.MovingCompare.OrbitWindow
import Q484.MovingCompare.OrbitSeparateScale
import Q484.MovingCompare.OrbitPrincipal29
import Q484.MovingCompare.OrbitCorrectedRank29
import Q484.MovingCompare.VaryingStream
open scoped NumberField
namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant Filter Q484.Smooth Q484.Tensor Q484.Scales Q484.Compression Q484.Readout
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6200000 in
theorem eventual_orbit_from_physical {M D₀ : ℕ → ℕ} (scale : PaperScale M D₀) {k : ℕ} (hk : 2 ≤ k) (d c exponent : ℕ) (model : ℝ) {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (hde : d₀+1 ≤ exponent+135) {a : ℝ} (ha : 0 < a) :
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
    (τ : K →ₐ[ℚ] ℂ) (r : ℕ) (B δ : ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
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
    ∀ {L : Type} [Field L] [NumberField L] [Algebra L K] [IsScalarTower ℚ L K]
      [FiniteDimensional L K] [IsGalois L K] [Fintype (K ≃ₐ[L] K)]
      (event : (K ≃ₐ[L] K) → Prop) (ii : L) (bound : ℝ) (degree b₀ : ℕ)
      [Nonempty (sliceData H n N s)] (dataEquiv : Fin b₀ ≃ sliceData H n N s),
    let u := auxU k m
    let rank := coordinateRank H n N s x ρ
    let prec := precision a m (D₀ i)
    let height := prec + 3*(m:ℝ)^10
    τ (algebraMap L K ii) = Complex.I →
    (∀ i j, ‖A i j‖ ≤ bound) → (∀ i j, ‖D i j‖ ≤ bound) →
    (N : ℝ)^n * bound ≤ 2^(gridM u E₀) →
    0 < n*s →
    Module.finrank ℚ K ≤ m^degree →
    |(NumberField.discr K : ℝ)| ≤ ((m : ℝ)^degree)^(Module.finrank ℚ K) →

    (∀ corr : Matrix I I K, ((1-corr).rank:ℝ)*smoothR m^29 ≤ Fintype.card I*(8*(c:ℝ)) →
      ∀ digits : Fin (n*s) × Bool → ℤ → List Ξ,
      (∀ t z, (digits t z).length ≤ k*(3*2^k)) →
      (∀ t z, ∀ y ∈ digits t z, ∃ l, boundedLetter m l ∧ encode t l = y) →
      ∀ j : ↥(badSet event), ∃ cap : ℕ,
      ∃ z : OrbitLetters (m := n) (s := s) τ j.val x (fun y => Z y * corr) digits,
      0 ≤ z.U ∧ z.U ≤ 2^(height/3) ∧ 0 ≤ z.V ∧ z.V ≤ 2^(height/3) ∧
      0 ≤ z.matrixSize ∧ z.matrixSize ≤ 2^budget ∧ z.digitSize ≤ 2^budget ∧
      z.digitError ≤ 2^(-(7/4:ℝ)*prec) ∧
      (∀ t y, ((digits t y).map fun l => (z.error l).rank).sum ≤ cap ∧
        (if (digits t y).isEmpty then Fintype.card ((z.H × z.A) × z.I) - Fintype.card I else 0) +
          ((digits t y).map z.cost).sum ≤ cap) ∧
      LetterVolume (n*s) b₀ u (Fintype.card z.A) (Fintype.card z.I)
        (Fintype.card z.H) (rank + (waveIndices x).card * (cap+cap))) →
    Nonempty (OrbitStream event u m degree budget (smoothR m) prec) := by
  have hk' : 0 < k := by omega
  filter_upwards [eventual_physical_principal scale hk d c exponent model hd₀,
    eventual_orbit_primary scale hk' hd₀, orbit_separate_scale scale hk' (exponent+5) ha,
    ((U_top hk').comp scale.m_top).eventually (eventually_ge_atTop 1024),
    ((U_top hk').comp scale.m_top).eventually (eventually_ge_atTop (k*(3*2^k))),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1),
    orbit_wave_scale scale hk, eventual_rank_family scale hk' 0 0] with i h hp hs₀ hu hl hR hWave hRanks
  intro m N s x H n J nz σ Λ F K I κ _ _ _ _ W _ _ _ _ _ _ _ _ _ _
  intro full idx e key v H₀ rest b f A D hda hA U V huv hvu τ r B δ hB hδ Ξ Z encode E₀ hdim he₀ hB₀ hδ₀
  dsimp only
  intro hn hm hi hrank hsample hP hsplit L _ _ _ _ _ _ _ event ii bound degree b₀ _ dataEquiv
  intro hii hA₀ hD₀ hM hs hK hdisc hlocal
  obtain ⟨hx,hx',hwave⟩ := hWave
  have hH : 0 < H := by
    have hz := hi
    rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_fin] at hz
    exact Nat.pos_of_ne_zero (fun hzero => by rw [hzero,zero_mul] at hz; omega)
  obtain ⟨hshift,hrd,_,_⟩ := hRanks e f hda hH (Nat.pos_of_ne_zero (fun hzero => by rw [hzero,zero_mul] at hs; omega)) hdim
  obtain ⟨corr,hcorr,digits,E,hE,he,hlen,hmem,⟨sizes⟩⟩ :=
    h W full idx e key v H₀ rest b f A D hda hA U V huv hvu τ.toRingHom r B δ hB hδ
      Z encode E₀ hdim he₀ hB₀ hδ₀ hn hm hi hrank hsample hP hsplit
  obtain ⟨hMW,hPW,hm₀,hP₀,_⟩ := hp hdim he₀ hB hB₀
  obtain ⟨hW,hR₀,hprec,hle,hscale,_⟩ := hs₀
  have hw : (m:ℝ)*smoothR m^d₀*smoothR m ≤ (m:ℝ)*smoothR m^((exponent+135:ℕ):ℝ) := by
    rw [Real.rpow_natCast,mul_assoc,← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hde) (Nat.cast_nonneg _)
  exact orbit_of_window τ ii hii e f A D bound hda hA₀ hD₀ x Z corr digits _
    (gridM (auxU k m) E₀) (gridP (auxU k m) E₀) _ E hE he hM hshift hrd hdim hu
    hm₀ hP₀ hx hx' dataEquiv sizes hs hK hdisc hW hR₀ hprec (hMW.trans hw) (hPW.trans hw)
    hwave _ hle hscale (fun t y => (hlen t y).trans hl) (hlocal corr hcorr digits hlen hmem)

end Q484.MovingCompare
