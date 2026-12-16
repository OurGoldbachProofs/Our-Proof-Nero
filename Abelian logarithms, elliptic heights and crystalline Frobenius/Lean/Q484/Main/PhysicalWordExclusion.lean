import Q484.Main.PhysicalWordNumeric
import Q484.Main.WordArithmetic
import Q484.Scales.WordActual
import Q484.Quant.PhysicalWordErrors
import Q484.Quant.WordEntry
import Q484.Quant.WordPlaces
import Q484.Stopping.PhysicalStation

namespace Q484.Main
open Q484.Division Q484.Upper Q484.General Q484.Quant Q484.Scales Filter
open Q484.Local Q484.Tensor Q484.Main Q484.Stopping Real
open scoped Classical NumberField
open Q484.Compression IsDedekindDomain Q484.Readout Q484.Smooth NumberField MvPolynomial Q484.Criterion Q484.Spectral

set_option maxRecDepth 12000
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false

theorem physical_word_exclusion {seq D : ℕ → ℕ} (scale : PaperScale seq D)
    {k : ℕ} (hk : 0 < k) {a α c C E β γ η : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hlt : α < 2*a) (hc : 0 ≤ c) (hC : c < C) (hE : C ≤ E)
    (hβ : C < β-1) (hγ : 0 ≤ γ) (hη : E < η) (hη' : β+γ+3 < η)
    {Base : Type} [Field Base] [NumberField Base]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (e : ℕ) (B : ℝ) (V : Type) [Fintype V] [DecidableEq V]
    {Γ : Type} (plan : PlanarInput Γ) :
    ∀ᶠ i in atTop,
      let U := auxU k (seq i)
      let t := U^100
      let P := precision a (seq i) (D i)
      let R := smoothR (seq i)
      ∀ {F I : Type} {H m₀ N s₀ : ℕ} [Field F] [NumberField F]
        [Fintype I] [DecidableEq I] [Algebra Base F]
        {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
        [NeZero N] [Nonempty (sliceData H m₀ N s₀)]
        [Nonempty ↥(primesOverFinset place (𝓞 F))] [Nonempty (F →ₐ[L] ℂ)]
        {bits M r T₀ d : ℕ} {B₀ y m height coeffMass : ℝ} {J : Ideal (𝓞 F)}
        {Ξ : Type} (letters : Ideal (𝓞 F) → Ξ → Matrix I I (MvPolynomial V F))
        (digitsOf : Fin (m₀*s₀) × Bool → ℤ → List Ξ)
        (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ B*(seq i:ℝ)^e)
        (hbase : R^(-γ) * (Module.finrank ℚ L:ℝ) < 2)
        (hu : 40 ≤ U) (hs : 0 < m₀*s₀) (hsize : H*N^m₀ ≤ 2^(U/2))
        (hn : m₀*s₀+1 ≤ U) (hd : Fintype.card I ≤ 2^U)
        (hgrid : (m₀*s₀+2)*d ≤ seq i^2) (hr : r ≤ 2^U)
        (hwave : (waveIndices y).card ≤ 2^U)
        (hB₀ : 0 ≤ B₀) (hwave' : ((waveIndices y).card:ℝ)*B₀ ≤ 2^T₀)
        (hbits : 1 ≤ bits) (hmb : (bits:ℝ) ≤ m)
        (hsmall : m ≤ 10*P) (hbudget₀ : 2*m*(((m₀*s₀:ℕ):ℝ)+2)*(0+(0+1:ℝ)*t+1) ≤ 29*P)
        (hU : (U:ℝ) ≤ (seq i:ℝ)*R^c) (hbits' : (bits:ℝ) ≤ (seq i:ℝ)*R^c)
        (hJ : normalizedLogNorm J ≤ (seq i:ℝ)*R^c*log 2)
        (hheight : height ≤ P*R^c*log 2)
        (hcomplex : ((U+U*(m₀*s₀+1)+(M+1)*2+(3*U+2*M+T₀+4)*(m₀*s₀)+1:ℕ):ℝ) ≤ (seq i:ℝ)*R^c)
        (hM : (M:ℝ) ≤ P*R^C) (hT : (T₀:ℝ) ≤ P*R^C)
        (hdeg : (d:ℝ) ≤ P*R^c) (hmass : 0 ≤ coeffMass) (hmass' : coeffMass ≤ (2:ℝ)^(P*R^c))
        {Rep Core Copies : Type} [Fintype Rep] [DecidableEq Rep] [Fintype Core] [DecidableEq Core]
        [Fintype Copies] [DecidableEq Copies] {regU r₁ rankWidth repeatFactor : ℕ}
        (encode : Fin (m₀*s₀) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
        {bound B₁ b₁ δ W : ℝ}
        (fiber : ∀ v ∈ primesOverFinset place (𝓞 F),
          ∀ (node : V → Fin (t*((0+1)*((m₀*s₀+2)*d))+1)) (φ : F →ₐ[L] ℂ),
          OrbitFiber (m₂ := seq i) (fun l => (letters v l).map (eval (fun j => ((node j).val : F))))
            φ.toRingHom encode Core Copies Rep regU r₁ y bound B₁ b₁ δ)
        (hB₁ : 0 ≤ B₁) (hb : 0 ≤ bound) (hW : 1 ≤ W) (hδ : 0 ≤ δ)
        (hwide : b₁ + δ ≤ W) (hcostR : r ≤ r₁)
        (hW' : W ≤ (2:ℝ)^(P*R^E)) (hB₁' : B₁ ≤ (2:ℝ)^(P*R^E))
        (hδ' : δ ≤ (2:ℝ)^(-3*(P*R^η))) (hb' : bound ≤ (2:ℝ)^((seq i:ℝ)^10))
        (hmem : ∀ t z, ∀ q ∈ digitsOf t z, ∃ l, boundedLetter (seq i) l ∧ encode t l = q)
        (hrep₀ : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊y^3/2⌋₊ →
          ∃ u : Fin k → ℤ, digitsOf t z = (digitLetters (seq i) u).map (encode t))
        (hcore : Fintype.card Core ≤ 2^(2*U))
        (hcardI : Fintype.card (Fin (Fintype.card Copies) × (Rep × Core)) +
          Fintype.card (Fin rankWidth) ≤ 2^(2*U))
        (hrep : 0 < repeatFactor)
        (hwidth : ⌊(Fintype.card Copies:ℝ)*Fintype.card Rep*Fintype.card Core*((regU:ℝ)^500)⁻¹⌋₊ ≤ rankWidth)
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
        ¬ PhysicalWordConflict (H := H) (m₀ := m₀) (s₀ := s₀) (N := N) (L := L)
          p place bits U M r T₀ t d B₀ y m P height coeffMass J letters digitsOf k := by
  have hβ₀ : 0 < β := by linarith
  have hη₂ : β-1 ≤ η := by linarith
  filter_upwards [word_arithmetic scale hk ha hα hlt hc hC p place e B,
    scale.word_actual hk ha (k*(3*2^k)) (e+1) (le_trans hc hC.le) hC hE hβ hη hη₂,
    physical_word_errors scale hk ha hα c (e+1) V hβ₀ hγ hη',
    word_entry scale a (β+γ+2), scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 2)] with i arithmetic actual errors entry hD hR
  intro U t P R F I H m₀ N s₀ _ _ _ _ _ L _ _ _ _ _ _ _ _ _ bits M r T₀ d B₀ y m height coeffMass J Ξ
    letters digitsOf hfield hbase hu hs hsize hn hd hgrid hr hwave hB₀ hwave' hbits hmb hsmall hbudget₀
    hU hbits' hJ hheight hcomplex hM hT hdeg hmass hmass' Rep Core Copies _ _ _ _ _ _ regU r₁ rankWidth
    repeatFactor encode bound B₁ b₁ δ W fiber hB₁ hb hW hδ hwide hcostR hW' hB₁' hδ' hb' hmem hrep₀
    hcore hcardI hrep hwidth stationC stationH hc₀ hh hcl hdim hgap hcard haux hrank conflict
  obtain ⟨G,_,hG,obs⟩ := conflict
  obtain ⟨hfield',hdisc,gain,hbudget⟩ := arithmetic height hfield hn hU hbits' hJ hheight hG
  letI := plan.inhabitedSystems
  obtain ⟨family,htpos,hdU,htlo,hthi,diag,atg,lower,tree,extn,wires⟩ :=
    physical_station (H := H) (N := N) plan hu hs hsize
  have hslice := (physical_station_scale (s₀ := s₀) hsize).1
  obtain ⟨hbad,hgood,hcap,hshift⟩ := actual (H := H) (m₀ := m₀) (N := N) (s₀ := s₀)
    (pairedProlongation (F := F) L) bits hfield' hslice hn hd hcore hwave hr hM hT hdisc hdeg hmass hmass'
    (zero_le_one.trans hW) hW' hB₁ hB₁' hδ hδ' hb hb'
  obtain ⟨hm,hq,hhalf,hq',htol₀,hsmall₀,htol,hsmall',est⟩ := errors
  obtain ⟨hprecision,hcardBits,hdigits,hterms,htail,herr⟩ :=
    est (L := L) (H := H) (m₀ := m₀) (N := N) (s₀ := s₀)
      (I := Fin (Fintype.card Copies) × (Rep × Core)) (J := Fin rankWidth)
      (primesOverFinset place (𝓞 F)) d bits M r T₀ (Fintype.card I) y B₀ (word_places p place F)
      hfield' hsize hgrid hcardI hbits hr hd hB₀ hwave' hcomplex
  obtain ⟨hentry,hw,hw',hmc,hmce,hmcd⟩ := entry
  have hr₀ : 2 ≤ R := hR
  have hr₁ : 1 ≤ R := le_trans (by norm_num) hr₀
  have hp : 0 < P := by
    have hD' : 0 < (D i:ℝ) := by exact_mod_cast (show 0 < D i from hD)
    exact mul_pos hm (Real.rpow_pos_of_pos hD' _)
  have hcost := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr₁ hβ.le) hp.le
  have hd1 : (2:ℝ)^(-(P*R^η)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.mpr (mul_nonneg hp.le (Real.rpow_nonneg (le_trans zero_le_one hr₁) _)))
  have heq : (2:ℝ)^((seq i:ℝ)^11) = (2:ℝ)^((seq i)^11) := by
    rw [← Nat.cast_pow, Real.rpow_natCast]
  exact obs hmb _ gain hsmall hbudget₀ htpos P R β γ η _ hp hr₀ hbase hcost hbudget _
    (Real.rpow_nonneg (by norm_num) _) hd1 hbad hgood (seq i) hm hq
    (Rep := Rep) (Core := Core) family hdU htlo hthi diag atg stationC stationH _
    hc₀ hh hcl rfl hdim hgap _ _ hhalf hq' htol₀ hsmall₀
    (Copies := Copies) (seq i) regU r₁ encode bound B₁ b₁ δ W fiber hB₁ hb hW hδ hwide hk hcostR
    hmem hrep₀ rankWidth repeatFactor hrep hwidth _ _ hentry hw hw' _ hmc hmce hmcd
    (hcap.trans_eq heq) hshift hprecision _ U hcardBits hdigits hterms lower tree extn wires
    hcard haux hrank htail herr htol hsmall'

end Q484.Main
