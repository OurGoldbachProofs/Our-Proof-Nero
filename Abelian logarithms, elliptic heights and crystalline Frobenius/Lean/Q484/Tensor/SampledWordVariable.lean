import Q484.Smooth.GridPhysicalExactVarying
import Q484.Main.SampledWordNumeric
import Q484.Tensor.SampledScale
namespace Q484.Tensor
open Q484.Scales Filter
open Q484.Division
open Q484.Local Q484.Tensor Q484.Main Q484.Stopping Real
open scoped Classical NumberField
open Q484.Compression IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

set_option linter.unusedVariables false in
set_option maxHeartbeats 8500000 in
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 8192 in
theorem sampledWordVariable {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k b : ℕ} (hk : 2 ≤ k) (hb : 0 < b) (c : ℕ) {C E T : ℝ}
    (hC : 1 ≤ C) (hT : C+1 < T) (hE : C ≤ E) :
    ∀ᶠ i in atTop,
    let m₂ := seq i
    let N := m₂^k
    let U := auxU k m₂
    let R := smoothR m₂
    let y := gridY m₂
    let s₀ := gridS k m₂
    let m₀ := b * ⌈(Q484.Scales.X m₂)^3⌉₊^k
    let J₂ := jetOrder m₂
    let L₀ := (1+⌈(Q484.Scales.X m₂)^3⌉₊)^k
    let n := k*(3*2^k)
    let Z := ⌈(m₂:ℝ)*R^E⌉₊
    let M := 2*⌈(m₂:ℝ)*R^C⌉₊
    let P₀ := (2*U+2*M+1)*U^3
    let T₀ := U+(U/2+Z+1)*n+1
    let bits := P₀+U+(2*U+2*M+T₀+1)+4
    let B₀ := (2:ℝ)^((U/2+Z+1)*n)

    ∀ [NeZero N] {F I V : Type} {H : ℕ} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {σ η κ : Type}
    [Fintype κ] [DecidableEq κ] (W : Type) [Fintype W] [DecidableEq W]
    [Fintype σ] [DecidableEq σ] [Fintype η] [DecidableEq η]
    [Nonempty (sliceData H m₀ N s₀)]
    (σ₀ : F →ₐ[ℚ] ℂ) (imag : L) (himag : imag ^ 2 = -1)
    (S : AddSubgroup (η → ZMod N)) [Fintype S] (h : η → ℂ) (hs : sampledBounds h m₂ k N S)
    (full : Finset σ) (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J₂)) ≃ Fin H)
    (e : I ≃ Fin H × (↥full → Fin m₂ × (Multiplicative S)))
    (key : Fin m₀ ↪ (Fin k → κ))
    (coord : Fin m₀ ↪ ↥full × η)
    (hi : S.index = m₂) (hη : Fintype.card η = b) (hκ : k * Fintype.card η ≤ c)
    (hf : full.card = ⌈(Q484.Scales.X m₂)^3⌉₊^k) (hrest : (fullᶜ).card ≤ L₀)
    (hW₂ : Fintype.card W ≤ m₂^(c*L₀)) (hH : 0 < H)
    (rest : W → (Fin k → κ) → (↥full → (Multiplicative S)) → ℂ × (σ → ℂ))
    (β : Fin m₀ → W → Fin k → κ → ℂ)
    (Uf Vf : Fin (m₀*s₀) × Bool → Matrix (Fin H) (Fin H) ℂ) (huv : ∀ t, Uf t * Vf t = 1) (hvu : ∀ t, Vf t * Uf t = 1)
    (rr : ℕ) (B₁ δ₁ : ℝ) (hB₁ : 1 ≤ B₁) (hδ₁ : 0 ≤ δ₁)
    {Ξ : Type} (letter : Ξ → Matrix I I F)
    (encode : Fin (m₀*s₀) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (J : Ideal (𝓞 F)) (hJ : J ≠ ⊥)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hlevel : C₀ ≤ (2:ℝ)^((m₂:ℝ)*R^E)) (hbase : B₁ ≤ (2:ℝ)^((m₂:ℝ)*R^C))
    (hround : δ₁ ≤ (2:ℝ)^(-(m₂:ℝ)*R^T)) (budget : (rr:ℝ)/Fintype.card I ≤ (R^18)⁻¹)
    (hden : ∀ t l, boundedLetter m₂ l → ∀ i j, IdealClears J (letter (encode t l) i j))
    (hsize₀ : ∀ t l, boundedLetter m₂ l → ∀ τ : F →+* ℂ, ∀ i j, ‖τ (letter (encode t l) i j)‖ ≤ C₀)
    (t d : ℕ)
    (fw : complexBallApproximation F)
    (letters : Ideal (𝓞 F) → Ξ → Matrix I I (MvPolynomial V F))
    (x : ∀ v, V → receiveField F p place v) (m prec height coeffMass : ℝ) (hm : 0 ≤ m) (hprec : 0 ≤ prec)
    (henv : jointEnvelope (K := F) (fun z => ∃ v : ↥(primesOverFinset place (𝓞 F)), ∃ L : List Ξ,
      L.length ≤ k * (3 * 2^k) ∧
      ∃ i j b, ((L.map (letters v.val)).prod i j).coeff b = z) height)
    (hfamily : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ L : List Ξ, L.length ≤ k * (3 * 2^k) → ∀ i j,
      let f := (L.map (letters v)).prod i j
      f.totalDegree ≤ d ∧ ∀ τ : F →ₐ[ℚ] ℂ, ∑ b ∈ f.support, ‖τ (f.coeff b)‖ ≤ coeffMass)
    (hmass : 0 ≤ coeffMass)
    (hlocal : ∀ v t (L : List Ξ), L.length ≤ k * (3 * 2^k) →
      (∀ a ∈ L, ∃ l, boundedLetter m₂ l ∧ encode t l = a) → ∀ i j,
      localPair ((2 : ℝ)^m) ((2 : ℝ)^(-40*prec))
        (algebraMap F (receiveField F p place v) ((L.map letter).prod i j))
        (eval (x v) (MvPolynomial.map (algebraMap F (receiveField F p place v))
          ((L.map (letters v.val)).prod i j)))) ,
    let ρ := (Fintype.card I:ℝ)/R^10
    let r := coordinateRank H m₀ N s₀ y ρ
    let window := fun (t : Fin (m₀*s₀) × Bool) (u : ℤ) => |u| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊
    let v := fun (rr : ↥full) (g : Multiplicative S) (p : Fin m₀) =>
      if (coord p).1 = rr then g.toAdd.val (coord p).2 else 0
    let H₀ := fun (rr : ↥full) (p : Fin m₀) => if (coord p).1 = rr then h (coord p).2 else 0
    let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m₂ J₂ (Multiplicative S)) W) idx
    let C := fun t => passiveTransport e e₀ (Uf t)
    let R := fun t => passiveTransport e₀ e (Vf t)
    let q := fun t : Fin (m₀*s₀) × Bool =>
      coordinatePhase (gridCoefficient full key v H₀ rest) (β (gridActive t)) (key (gridActive t))
    let P := fun t l => C t * selectionAlphabet N Finset.univ (q t) (spectatorAction W (labelAction full m₂ J₂)) l * R t
    (∀ t l, boundedLetter m₂ l → ∀ i j, ‖P t l i j‖ ≤ B₁) →
    (∀ t l, boundedLetter m₂ l → ∃ L E : Matrix I I ℂ,
      (letter (encode t l)).map σ₀.toRingHom = P t l + L + E ∧ L.rank ≤ rr ∧ ∀ i j, ‖E i j‖ ≤ δ₁) →
    r ≤ Fintype.card I / (8*U^500) ∧
    (bits:ℝ) ≤ (m₂:ℝ)*(smoothR m₂)^(E+1) ∧
    ((U+U*(m₀*s₀+1)+(M+1)*2+(3*U+2*M+T₀+4)*(m₀*s₀)+1:ℕ):ℝ) ≤ (m₂:ℝ)*(smoothR m₂)^(E+1) ∧
    ((3*U+2*M+2*T₀+5:ℕ):ℝ) ≤ (m₂:ℝ)*(smoothR m₂)^(E+1) ∧ (waveIndices y).card ≤ 2^U ∧
    Fintype.card I ≤ 2^(U/2) ∧ m₀*s₀+1 ≤ U ∧ 1024 ≤ U ∧ U^400 ≤ 2*U+2*M+1 ∧
    0 ≤ y ∧ (U:ℝ)^1203 ≤ y^3 ∧
    ∃ digits : Fin (m₀*s₀) × Bool → ℤ → List Ξ,
      (∀ t u, (digits t u).length ≤ k * (3 * 2^k)) ∧
      (∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m₂ l ∧ encode t l = a) ∧
      (∀ t u, window t u → ∃ d : Fin k → ℤ, digits t u = (digitLetters m₂ d).map (encode t)) ∧
    PhysicalWordConflict (H := H) (m₀ := m₀) (s₀ := s₀) (N := N) (L := L)
      p place bits U M r T₀ t d B₀ y m prec height coeffMass (J ^ (k * (3 * 2^k)))
        letters digits k := by
  filter_upwards [sampledScale scale hk hb c hC hT hE] with i hscale
  intro m₂ N U R y s₀ m₀ J₂ L₀ n Z M P₀ T₀ bits B₀ nz F I V H _ _ _ _ _ _
  intro Base _ _ _ L _ _ _ _ _ p _ _ place _ _ σ η κ _ _ W _ _ _ _ _ _ _
  intro σ₀ imag himag S _ h hs full idx e key coord hi hη hκ hf hrest hW₂ hH rest β Uf Vf huv hvu
  intro rr B₁ δ₁ hB₁ hδ₁ Ξ letter encode J hJ C₀ hC₀ hlevel hbase hround budget hden hsize₀
  intro t d fw letters x m prec height coeffMass hm hprec henv hfamily hmass hlocal
  intro ρ r window v H₀ e₀ Cl Rl q P hP hw
  obtain ⟨hm₂,hu,hε₁,hM,hsmall,hsize,hrank,hrd,hbits₀,hd,hn,hu₀,hm₀,hp,hx,hx',
      hB₀,hR₁,hr₁,hbits,hW,hwidth,hwave⟩ :=
    hscale S h hs hi hη hκ full hf hrest hW₂ idx e coord hH rr B₁ δ₁ C₀ hB₁ hδ₁ hC₀
      hlevel hbase hround budget
  refine ⟨hr₁,hbits,hW,hwidth,hwave,hd,hn,hu₀,hm₀,hx,hx',?_⟩
  let A := jointMatrix (fun _ : ↥full => sampleForward (latticePair S) (latticeNode h) m₂)
  obtain ⟨D,hda,_,ha,hd₁,hA⟩ := joint_grid_input S h hs coord
  obtain ⟨digits,err,herr,he₀,hl,hmem,hrep⟩ :=
    gridPhysicalExactVarying W full idx e key v H₀ (fun _ => rest)
      (fun t => β (gridActive t)) (jointFrequency coord) A D hda hA Uf Vf huv hvu
      σ₀.toRingHom rr B₁ δ₁ hB₁ hδ₁ letter encode window ρ (1/(2:ℝ)^(P₀+U+2))
      hm₂ hu hε₁ hR₁ hP hw
  refine ⟨digits,hl,hmem,hrep,?_⟩
  obtain ⟨hden₀,hall⟩ := encodedDen J C₀ hC₀ letter encode digits hl hmem hden hsize₀
  have hB : 0 ≤ B₀ := le_trans (by positivity) hB₀
  exact physicalWordNumeric (L := L) p place fw σ₀ imag himag bits e (jointFrequency coord)
    A D hda ha hd₁ y err (fun t u => ((digits t u).map letter).prod)
    herr he₀ hM hsmall hsize hrank hrd hbits₀ hd hn hu₀ hm₀ hp hx hx' _ (pow_ne_zero _ hJ)
    (fun t u _ => hden₀ t u) hB (fun t u _ τ i j => (hall t u τ i j).trans hB₀)
    t d letters digits k (fun t u _ => hl t u) x m prec height coeffMass hm hprec henv hfamily hmass
    (fun v t z _ => hlocal v t _ (hl t z) (hmem t z))

end Q484.Tensor

