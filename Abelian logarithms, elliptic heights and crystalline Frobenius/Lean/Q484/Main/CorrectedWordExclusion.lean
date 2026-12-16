import Q484.Main.VariableWordExclusion
import Q484.Main.WordGridCharge
import Q484.Criterion.DiscPhysicalScale
import Q484.Scales.BoxWord
import Q484.Compression.PhysicalWordDimensionData
import Q484.PositiveSection.VariablePhysical

namespace Q484.Main
open Q484.Division Q484.Upper Q484.General Q484.Quant Q484.Scales Filter
open Q484.Local Q484.Tensor Q484.Main Q484.Stopping Real
open scoped Classical NumberField
open Q484.Compression IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

set_option maxRecDepth 12000
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1100
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false

open Q484.PositiveSection

theorem corrected_word_exclusion {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k b : ℕ} (hk : 2 ≤ k) (hb : 0 < b) (c d₀ cc : ℕ) (hd₀ : 2 ≤ d₀)
    {a α E u f j z₀ : ℝ} (ha : 0 < a) (hα : 0 < α) (hlt : α < 2*a)
    (hE : (d₀:ℝ)-1 ≤ E) (hf₀ : E+2 ≤ f) (huf : u+1 ≤ f) (hj : f+1 ≤ j)
    (hz : max (3*(10*z₀)+1) (2*(10*z₀+1)+1)+1 ≤ j)
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base ℂ]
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
    let height := prec*R^u
    let d := ⌊height⌋₊
    let coeffMass := (2:ℝ)^height
    let tol := (2:ℝ)^(-3*prec*R^((j+8)+1))
    let δ₀ := (1/2:ℝ)^(⌈precision 0 m₂ (deg i) * R^((d₀+1:ℕ):ℝ)⌉₊ / 8)
    ∀ [NeZero N] {F I Core : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Algebra Base F] [FiniteDimensional Base F]
    [Nonempty ↥(primesOverFinset place (𝓞 F))] [Nonempty (F →ₐ[Base] ℂ)]
    [Fintype Core] [DecidableEq Core] (r : ℕ),
    let H := Fintype.card Core
    let copies := uniformActive (N^m₀) r (U*((waveIndices y).card+1))
    PhysicalWordSizes r I Core m₀ N s₀ U y →
    ∀ {σ η κ : Type}
    [Fintype κ] [DecidableEq κ] (W : Type) [Fintype W] [DecidableEq W]
    [Fintype σ] [DecidableEq σ] [Fintype η] [DecidableEq η]
    (σ₀ : F →ₐ[ℚ] ℂ) (imag : Base) (himag : imag ^ 2 = -1)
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
    {Ξ : Type} (A : Ξ → Matrix I I F) (corr : Matrix I I F)
    (encode : Fin (m₀*s₀) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (hcorr : ((1-corr).rank:ℝ)*R^29 ≤ Fintype.card I * (8*(cc:ℝ)))
    (rates : letterRates p place ((m₂:ℝ)*R^E) (fun i => A i * corr))
    (fw : complexBallApproximation F)
    (letters : Ideal (𝓞 F) → Ξ → Matrix I I (MvPolynomial V F))
    (x : ∀ v, V → receiveField F p place v)
    (henv : jointEnvelope (K := F) (fun z => ∃ v : ↥(primesOverFinset place (𝓞 F)), ∃ L : List Ξ,
      L.length ≤ k * (3 * 2^k) ∧
      ∃ i j b, ((L.map (letters v.val)).prod i j).coeff b = z) height)
    (hfamily : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ L : List Ξ, L.length ≤ k * (3 * 2^k) → ∀ i j,
      let f := (L.map (letters v)).prod i j
      f.totalDegree ≤ d ∧ ∀ τ : F →ₐ[ℚ] ℂ, ∑ b ∈ f.support, ‖τ (f.coeff b)‖ ≤ coeffMass)
    (hlocal : ∀ v t (L : List Ξ), L.length ≤ k * (3 * 2^k) →
      (∀ a ∈ L, ∃ l, boundedLetter m₂ l ∧ encode t l = a) → ∀ i j,
      localPair ((2 : ℝ)^m) ((2 : ℝ)^(-40*prec))
        (algebraMap F (receiveField F p place v) ((L.map (fun a => A a * corr)).prod i j))
        (eval (x v) (MvPolynomial.map (algebraMap F (receiveField F p place v))
          ((L.map (letters v.val)).prod i j))))
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ B*(m₂:ℝ)^e₁)
    (fiber : ∀ v ∈ primesOverFinset place (𝓞 F),
      ∀ (node : V → Fin (t*((0+1)*((m₀*s₀+2)*d))+1)) (φ : F →ₐ[Base] ℂ),
      OrbitFiber (m₂ := m₂) (fun l => (letters v l).map (eval (fun j => ((node j).val : F))))
        φ.toRingHom encode Core (Fin copies) (Fin r) U (Fintype.card I / (8*U^500)) y
        ((2:ℝ)^((m₂:ℝ)^(10:ℝ))) ((2:ℝ)^(prec*R^(3*(10*z₀)+1)))
        ((2:ℝ)^(prec*R^(2*(10*z₀+1)+1))) (tol+tol)),
    let v := fun (rr : ↥full) (g : Multiplicative S) (p : Fin m₀) =>
      if (coord p).1 = rr then g.toAdd.val (coord p).2 else 0
    let H₀ := fun (rr : ↥full) (p : Fin m₀) => if (coord p).1 = rr then h (coord p).2 else 0
    let e₀ := passiveEquiv (spectatorEquiv (orbitEquiv full m₂ (jetOrder m₂) (Multiplicative S)) W) idx
    let C := fun t => passiveTransport e e₀ (Uf t)
    let R₀ := fun t => passiveTransport e₀ e (Vf t)
    let q := fun t : Fin (m₀*s₀) × Bool =>
      coordinatePhase (gridCoefficient full key v H₀ rest) (β (gridActive t)) (key (gridActive t))
    let P := fun t l => C t * selectionAlphabet N Finset.univ (q t) (spectatorAction W (labelAction full m₂ (jetOrder m₂))) l * R₀ t
    ¬ physicalOutput I (Fin (m₀*s₀) × Bool) k F m₂ d₀ R δ₀ σ₀.toRingHom
      (fun t l => A (encode t l)) P := by
  have hd₀' : (2:ℝ) ≤ d₀ := by exact_mod_cast hd₀
  have hC : 1 ≤ (d₀:ℝ)-1 := by linarith
  have hT : (d₀:ℝ)-1+1 < (d₀:ℝ)+1/2 := by linarith
  have hfe : max E 0 + 2 ≤ f := by rw [max_eq_left (by linarith : 0 ≤ E)]; exact hf₀
  filter_upwards [variable_word_exclusion scale hk hb c hC hT hE ha hα hlt
      (show E+1 ≤ f by linarith) (show f < f+1 by linarith) hj
      (show f+1 < f+3-1 by linarith) (show (0:ℝ) ≤ 1 by norm_num)
      (show j < j+8 by linarith) (show f+3+1+3 < j+8 by linarith) p place e₁ B V plan,
    variablePhysical scale k d₀ cc E hd₀ p place, scale.box_word Base ha zero_lt_one z₀ (j+8) j hz,
    word_grid_charge scale k a huf, discPhysicalScale scale k ha hfe] with i excl phys box grid disc
  intro m₂ N U R y s₀ m₀ m prec t height d coeffMass tol δ₀ nz F I Core _ _ _ _ _ _ _ _ _ _ r H copies dims
  intro σ η κ _ _ W _ _ _ _ _ _ σ₀ imag himag S _ h hs full idx e key coord hi hη hκ hf hrest hW₂ hH
    rest β Uf Vf huv hvu Ξ A corr encode hcorr rates fw letters x henv hfamily hlocal hfield fiber
    v H₀ e₀ Cl Rl q P hphys
  obtain ⟨hne,_,hsteps,hsize,hn,_,_,rankWidth,repeatFactor,stationC,stationH,hcore,hcardI,hrep,hwidth,
    hc₀,hh,hcl,hdim,hgap,hcard,haux,hrank⟩ := dims
  letI := hne
  obtain ⟨J,hJ,hJ',hden,C₀,hC₀,hlevel,hsize₀,rr,B₁,δ₁,hB₁,hδ₁,hbase,hround,budget,hP,hw⟩ :=
    phys σ₀.toRingHom A encode P corr hphys hcorr rates
  obtain ⟨hL,hB₂,hb₂,hW₁,hδ,hwide,hW₁',hB₂',hδ',hb'⟩ := box
  obtain ⟨hheight,hdeg,hmass,hmass',hgrid⟩ := grid
  obtain ⟨_,_,hsmall,hbudget,_⟩ := disc
  exact excl (H := H) (L := Base) (F := F) (I := I) (Rep := Fin r) (Core := Core)
    (Copies := Fin copies) (rankWidth := rankWidth) (repeatFactor := repeatFactor)
    (stationC := stationC) (stationH := stationH)
    (W₁ := (2:ℝ)^(prec*R^(2*(10*z₀+1)+1))+(tol+tol))
    W σ₀ imag himag S h hs full idx e key coord hi hη hκ hf hrest hW₂ hH rest β Uf Vf huv hvu
    rr B₁ δ₁ hB₁ hδ₁ (fun a => A a * corr) encode J hJ C₀ hC₀ hlevel hbase hround budget hden hsize₀
    d fw letters x height coeffMass henv hfamily hmass hlocal hfield hL hsteps hsize (hgrid _ hn)
    hsmall (hbudget _ hn) hJ' hheight hdeg hmass' fiber hB₂ hb₂ hW₁ hδ hwide hW₁' hB₂' hδ' hb'
    hcore hcardI hrep hwidth hc₀ hh hcl hdim hgap hcard haux hrank hP hw

end Q484.Main
