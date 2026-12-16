import Q484.PositiveSection.RegisterPhysicalInput
import Q484.MovingCompare.OrbitConditionedWindow
open scoped NumberField
namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant Filter Q484.Smooth Q484.Tensor Q484.Scales Q484.Compression Q484.Readout
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6200000 in
theorem eventual_orbit_register_window {M D₀ : ℕ → ℕ} (scale : PaperScale M D₀) {k : ℕ} (hk : 2 ≤ k) (d c exponent : ℕ) {d₀ : ℕ} (hd₀ : 2 ≤ d₀)
    (hde : d₀ ≤ exponent+135) {a : ℝ} (ha : 0 < a) :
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
    (τ : K →ₐ[ℚ] ℂ) 
    {Ξ : Type} (Z : Ξ → Matrix I I K) 
    (encode : Fin (n*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)


    (hdim : Fintype.card I ≤ 2^(auxU k m/2)),
    let δ := (1/2:ℝ)^(⌈precision 0 m (D₀ i) * smoothR m ^ ((d₀+1:ℕ):ℝ)⌉₊/8)
    let ρ := (Fintype.card I : ℝ) / smoothR m^10
    let X := (RetainedBox full m J × (↥full → Λ)) × W
    let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m J Λ) W) idx
    let C := fun t => passiveTransport e e₀ (U t)
    let R := fun t => passiveTransport e₀ e (V t)
    let q := fun t : Fin (n*s) × Bool =>
      coordinatePhase (gridCoefficient full key v H₀ (rest t)) (b t) (key (gridActive t))
    let P := fun t l => C t * selectionAlphabet N Finset.univ (q t) (spectatorAction W (labelAction full m J)) l * R t
    n = d^k*full.card → m * Fintype.card Λ = N^(d^k) → 0 < Fintype.card I →

    let budget := (m:ℝ)*smoothR m^((exponent+135:ℕ):ℝ)
    (∃ corr : Matrix I I K,
      ((1-corr).rank:ℝ) * smoothR m^29 ≤ Fintype.card I * (8 * (c:ℝ)) ∧
      ∀ {n' l' : ℕ} (x' : ℝ) (digits : Fin (n'*l') × Bool → ℤ → List Ξ),
        (∀ t z, (digits t z).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n') (l := l') x' (fun a => Z a * corr) digits budget ((2:ℝ)^budget))) →
    Q484.PositiveSection.physicalOutput I (Fin (n*s) × Bool) k K m d₀ (smoothR m) δ τ.toRingHom (fun t l => Z (encode t l)) P →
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
    bound ≤ 2^((m:ℝ)*smoothR m^(d₀-1)) →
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
  filter_upwards [eventual_orbit_conditioned_window scale hk d c exponent 1
    (show 1 ≤ d₀-1 by omega) (by omega) ha] with i h
  intro m N s x H n J nz σ Λ F K I κ _ _ _ _ W _ _ _ _ _ _ _ _ _ _
  intro full idx e key v H₀ rest b f A D hda hA U V huv hvu τ Ξ Z encode hdim
  intro δ
  dsimp only
  intro hn hm hi hsample hphys
  obtain ⟨B,hB,hB₀,hP,r,hrank,hsplit⟩ := hphys
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδ₀ : δ ≤ (1/2:ℝ)^(⌈precision 0 m (D₀ i) * smoothR m ^ ((d₀-1+2:ℕ):ℝ)⌉₊/8) := by
    rw [show d₀-1+2 = d₀+1 by omega]
  intro L _ _ _ _ _ _ _ event ii bound degree b₀ _ dataEquiv hii hA₀ hD₀ hb hs hK hdisc hlocal
  exact h W full idx e key v H₀ rest b f A D hda hA U V huv hvu τ r B δ hB hδ Z encode
    hdim hB₀ hδ₀ hn hm hi hrank hsample hP hsplit event ii bound degree b₀ dataEquiv
    hii hA₀ hD₀ hb hs hK hdisc hlocal

end Q484.MovingCompare


