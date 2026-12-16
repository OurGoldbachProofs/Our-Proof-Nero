import Q484.Tensor.SampledWordVariable
import Q484.Tensor.WordSizeConsequences
import Q484.Main.PhysicalWordExclusion

namespace Q484.Main
open Q484.Division Q484.Upper Q484.General Q484.Quant Q484.Scales Filter
open Q484.Local Q484.Tensor Q484.Main Q484.Stopping Real
open scoped Classical NumberField
open Q484.Compression IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

set_option maxRecDepth 12000
set_option Elab.async false
set_option maxHeartbeats 630000
set_option exponentiation.threshold 1100
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false

theorem variable_word_exclusion {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k b : ℕ} (hk : 2 ≤ k) (hb : 0 < b) (c : ℕ) {C E T : ℝ}
    (hC : 1 ≤ C) (hT : C+1 < T) (hE : C ≤ E)
    {a α f g j β₀ γ η₀ : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hlt : α < 2*a) (hf₀ : E+1 ≤ f) (hg : f < g) (hj : g ≤ j)
    (hβ : g < β₀-1) (hγ : 0 ≤ γ) (hη₀ : j < η₀) (hη' : β₀+γ+3 < η₀)
    {Base : Type} [Field Base] [NumberField Base]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (e₁ : ℕ) (B : ℝ) (V : Type) [Fintype V] [DecidableEq V]
    {Γ : Type} (plan : PlanarInput Γ) :
    ∀ᶠ i in atTop,
    let m₂ := seq i
    let N := m₂^k
    let U := auxU k m₂
    let R := smoothR m₂
    let y := gridY m₂
    let s₀ := gridS k m₂
    let m₀ := b * ⌈(Q484.Scales.X m₂)^3⌉₊^k
    let m := (m₂:ℝ)*R^f
    let prec := precision a m₂ (deg i)
    let t := U^100
    ∀ [NeZero N] {F I : Type} {H : ℕ} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Algebra Base F]
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    [Nonempty ↥(primesOverFinset place (𝓞 F))] [Nonempty (F →ₐ[L] ℂ)]
    {σ η κ : Type}
    [Fintype κ] [DecidableEq κ] (W : Type) [Fintype W] [DecidableEq W]
    [Fintype σ] [DecidableEq σ] [Fintype η] [DecidableEq η]
    [Nonempty (sliceData H m₀ N s₀)]
    (σ₀ : F →ₐ[ℚ] ℂ) (imag : L) (himag : imag ^ 2 = -1)
    (S : AddSubgroup (η → ZMod N)) [Fintype S] (h : η → ℂ) (hs : sampledBounds h m₂ k N S)
    (full : Finset σ) (idx : ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card (jetOrder m₂))) ≃ Fin H)
    (e : I ≃ Fin H × (↥full → Fin m₂ × (Multiplicative S)))
    (key : Fin m₀ ↪ (Fin k → κ))
    (coord : Fin m₀ ↪ ↥full × η)
    (hi : S.index = m₂) (hη : Fintype.card η = b) (hκ : k * Fintype.card η ≤ c)
    (hf : full.card = ⌈(Q484.Scales.X m₂)^3⌉₊^k) (hrest : (fullᶜ).card ≤ ((1+⌈(Q484.Scales.X m₂)^3⌉₊)^k))
    (hW₂ : Fintype.card W ≤ m₂^(c*((1+⌈(Q484.Scales.X m₂)^3⌉₊)^k))) (hH : 0 < H)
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
    (d : ℕ)
    (fw : complexBallApproximation F)
    (letters : Ideal (𝓞 F) → Ξ → Matrix I I (MvPolynomial V F))
    (x : ∀ v, V → receiveField F p place v) (height coeffMass : ℝ)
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
          ((L.map (letters v.val)).prod i j))))
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ B*(m₂:ℝ)^e₁)
    (hL : R^(-γ) * (Module.finrank ℚ L:ℝ) < 2)
    (hsteps : 0 < m₀*s₀) (hsize : H*N^m₀ ≤ 2^(U/2))
    (hgrid : (m₀*s₀+2)*d ≤ m₂^2)
    (hsmall : m ≤ 10*prec) (hbudget₀ : 2*m*(((m₀*s₀:ℕ):ℝ)+2)*(0+(0+1:ℝ)*t+1) ≤ 29*prec)
    (hJ' : normalizedLogNorm J ≤ (m₂:ℝ)*R^E)
    (hheight : height ≤ prec*R^f*log 2)
    (hdeg : (d:ℝ) ≤ prec*R^f) (hmass' : coeffMass ≤ (2:ℝ)^(prec*R^f))
    {Rep Core Copies : Type} [Fintype Rep] [DecidableEq Rep] [Fintype Core] [DecidableEq Core]
    [Fintype Copies] [DecidableEq Copies] {rankWidth repeatFactor : ℕ}
    {bound B₂ b₁ δ W₁ : ℝ}
    (fiber : ∀ v ∈ primesOverFinset place (𝓞 F),
      ∀ (node : V → Fin (t*((0+1)*((m₀*s₀+2)*d))+1)) (φ : F →ₐ[L] ℂ),
      OrbitFiber (m₂ := m₂) (fun l => (letters v l).map (eval (fun j => ((node j).val : F))))
        φ.toRingHom encode Core Copies Rep U (Fintype.card I / (8*U^500)) y bound B₂ b₁ δ)
    (hB₂ : 0 ≤ B₂) (hb₂ : 0 ≤ bound) (hW₁ : 1 ≤ W₁) (hδ : 0 ≤ δ)
    (hwide : b₁ + δ ≤ W₁)
    (hW₁' : W₁ ≤ (2:ℝ)^(prec*R^j)) (hB₂' : B₂ ≤ (2:ℝ)^(prec*R^j))
    (hδ' : δ ≤ (2:ℝ)^(-3*(prec*R^η₀))) (hb' : bound ≤ (2:ℝ)^((m₂:ℝ)^10))
    (hcore : Fintype.card Core ≤ 2^(2*U))
    (hcardI : Fintype.card (Fin (Fintype.card Copies) × (Rep × Core)) +
      Fintype.card (Fin rankWidth) ≤ 2^(2*U))
    (hrep : 0 < repeatFactor)
    (hwidth : ⌊(Fintype.card Copies:ℝ)*Fintype.card Rep*Fintype.card Core*((U:ℝ)^500)⁻¹⌋₊ ≤ rankWidth)
    {stationC stationH : ℝ}
    (hc₀ : 0 ≤ stationC) (hh : 0 ≤ stationH) (hcl : stationC ≤ (U:ℝ))
    (hdim : stationC + stationH ≤ ((m₀*s₀:ℕ):ℝ) +
      log (Fintype.card (sliceData H m₀ N s₀)) / log 2 + ((U:ℝ)^100)⁻¹)
    (hgap : 1 ≤ ((m₀*s₀:ℕ):ℝ) - 2 * stationH)
    (hcard : (Fintype.card (Fin repeatFactor × Rep) : ℝ) ≤ exp (stationC * log 2))
    (haux : (Fintype.card (Fin (packingBound (Fintype.card Copies) repeatFactor (m₀*s₀)) × Core) : ℝ) ≤
      exp (stationH * log 2))
    (hrank : (rankWidth : ℝ) ≤ (Fintype.card (Fin repeatFactor × Rep) : ℝ) *
      Fintype.card (Fin (packingBound (Fintype.card Copies) repeatFactor (m₀*s₀)) × Core) * ((U:ℝ)^500)⁻¹),
    let v := fun (rr : ↥full) (g : Multiplicative S) (p : Fin m₀) =>
      if (coord p).1 = rr then g.toAdd.val (coord p).2 else 0
    let H₀ := fun (rr : ↥full) (p : Fin m₀) => if (coord p).1 = rr then h (coord p).2 else 0
    let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m₂ (jetOrder m₂) (Multiplicative S)) W) idx
    let C := fun t => passiveTransport e e₀ (Uf t)
    let R := fun t => passiveTransport e₀ e (Vf t)
    let q := fun t : Fin (m₀*s₀) × Bool =>
      coordinatePhase (gridCoefficient full key v H₀ rest) (β (gridActive t)) (key (gridActive t))
    let P := fun t l => C t * selectionAlphabet N Finset.univ (q t) (spectatorAction W (labelAction full m₂ (jetOrder m₂))) l * R t
    (∀ t l, boundedLetter m₂ l → ∀ i j, ‖P t l i j‖ ≤ B₁) →
    (∀ t l, boundedLetter m₂ l → ∃ L E : Matrix I I ℂ,
      (letter (encode t l)).map σ₀.toRingHom = P t l + L + E ∧ L.rank ≤ rr ∧ ∀ i j, ‖E i j‖ ≤ δ₁) →
    False := by
  have hk' : 0 < k := by omega
  have hf' : 0 ≤ f := by linarith
  filter_upwards [sampledWordVariable scale hk hb c hC hT hE, wordIdealEventually scale k hf₀,
    physical_word_exclusion scale hk' ha hα hlt hf' hg hj hβ hγ hη₀ hη' p place e₁ B V plan,
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 2)] with i sampled ideal excl hD hR
  intro m₂ N U R y s₀ m₀ m prec t nz F I H _ _ _ _ _ L _ _ _ _ _ _ _ σ η κ _ _ W _ _ _ _ _ _ _
  intro σ₀ imag himag S _ h hs full idx e key coord hi hη hκ hf hrest hW₂ hH rest β Uf Vf huv hvu
  intro rr B₁ δ₁ hB₁ hδ₁ Ξ letter encode J hJ C₀ hC₀ hlevel hbase hround budget hden hsize₀
  intro d fw letters x height coeffMass henv hfamily hmass hlocal hfield hL hsteps hsize hgrid
    hsmall hbudget₀ hJ' hheight hdeg hmass' Rep Core Copies _ _ _ _ _ _ rankWidth repeatFactor
    bound B₂ b₁ δ W₁ fiber hB₂ hb₂ hW₁ hδ hwide hW₁' hB₂' hδ' hb' hcore hcardI hrep hwidth
    stationC stationH hc₀ hh hcl hdim hgap hcard haux hrank v H₀ e₀ Cl Rl q P hP hw
  have hr₀ : 2 ≤ R := hR
  have hR₀ : 0 < R := lt_of_lt_of_le (by norm_num) hr₀
  have hm : 0 ≤ m := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hR₀.le _)
  have hp : (m₂:ℝ) ≤ prec := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (by exact_mod_cast hD : (1:ℝ) ≤ deg i) (by positivity : 0 ≤ 2*a))
  obtain ⟨hr,hbits,hcomplex,_,hwave,hd,hn,hu,_,_,_,digits,_,hmem,hrep₀,conflict⟩ :=
    sampled p place W σ₀ imag himag S h hs full idx e key coord hi hη hκ hf hrest hW₂ hH
      rest β Uf Vf huv hvu rr B₁ δ₁ hB₁ hδ₁ letter encode J hJ C₀ hC₀ hlevel hbase hround budget
      hden hsize₀ t d fw letters x m prec height coeffMass hm ((Nat.cast_nonneg _).trans hp)
      henv hfamily hmass hlocal hP hw
  obtain ⟨hU,hM,hT₀,hbits',hb₀,hr₀',hB₀,hwave'⟩ := wordSizeConsequences
    ⌈(m₂:ℝ)*R^E⌉₊ (k*(3*2^k)) _ (2*⌈(m₂:ℝ)*R^C⌉₊) hr hbits hwave hd hr₀ hf₀
  have hscale := wordScaleMono hp hr₀ hg.le
  have ex₁ := excl (Rep := Rep) (Core := Core) (Copies := Copies) (rankWidth := rankWidth) (repeatFactor := repeatFactor)
    (regU := U) (r₁ := Fintype.card I / (8*U^500)) (bits := (2*U+2*(2*⌈(m₂:ℝ)*R^C⌉₊)+1)*U^3+U+
    (2*U+2*(2*⌈(m₂:ℝ)*R^C⌉₊)+(U+(U/2+⌈(m₂:ℝ)*R^E⌉₊+1)*(k*(3*2^k))+1)+1)+4)
    (T₀ := U+(U/2+⌈(m₂:ℝ)*R^E⌉₊+1)*(k*(3*2^k))+1)
    (B₀ := (2:ℝ)^((U/2+⌈(m₂:ℝ)*R^E⌉₊+1)*(k*(3*2^k))))
    (height := height) (coeffMass := coeffMass) (y := y) (r := coordinateRank H m₀ N s₀ y ((Fintype.card I:ℝ)/R^10))
    (M := 2*⌈(m₂:ℝ)*R^C⌉₊) (J := J^(k*(3*2^k))) (m := m) (d := d)
    (H := H) (N := N) (m₀ := m₀) (s₀ := s₀) (L := L) letters digits hfield hL
    (le_trans (by decide : 40 ≤ 1024) hu) hsteps hsize hn
    (hd.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _))) hgrid hr₀' hwave
    hB₀ hwave' hb₀ hbits' hsmall hbudget₀ hU hbits' (ideal J hJ') hheight
    (hcomplex.trans (wordScaleMono le_rfl hr₀ hf₀)) (hM.trans hscale) (hT₀.trans hscale)
    hdeg hmass hmass'
  have ex₂ := ex₁ (stationC := stationC) (stationH := stationH)
    (W := W₁) encode fiber hB₂ hb₂ hW₁ hδ hwide hr hW₁' hB₂' hδ' hb' hmem hrep₀
  have ex₃ := ex₂ hcore hcardI hrep hwidth hc₀ hh hcl hdim hgap hcard haux hrank
  exact ex₃ conflict

end Q484.Main
