import Q484.ChartPhysical.Installed
import Q484.ChartPhysical.Rank31
import Q484.ChartPhysical.PaperRank31
import Q484.ChartPhysical.Order
import Q484.Compression.PhysicalRegisterSize

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.ChartPhysical
open Q484.PositiveSection
open Q484.FourierCut Q484.Criterion Q484.Tensor Q484.Scales Q484.MovingCompare
open Q484.Upper Q484.Smooth Q484.Stopping Q484.Main Q484.Corners Q484.Compression Q484.Readout Q484.Arch
open scoped Classical Fin.CommRing NumberField
noncomputable section
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open Q484.Local Q484.Division Q484.Geometry Q484.TangentBase Q484.Spread Q484.ReceivingFull
set_option linter.unusedVariables false

open Q484.General NumberField IsDedekindDomain Filter MvPolynomial

def CubeStage {F : Type} [Field F] [NumberField F] [Algebra F ℂ] {k n : ℕ}
    {V : AbelianVariety F} {Ext : VectorExtension V}
    {ρ : Type} [Fintype ρ] {base : fieldSource F ⟶ Ext.total}
    (C : RegularChart Ext.total base ρ) (params : Ext.parameters (Fin n)) (good : chartGood params)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin))
    (mark : lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin))
    (Δ : Fin n → Γ(Ext.total.left,C.U) → Γ(Ext.total.left,C.U))
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 F)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (d₀ g cc aux : ℕ)
    (m₀ height c b₀ e₁ a : ℕ) (α expo B H₀ G₁ radius rad Hw : ℝ)
    (D₀ d' w₀ : ℕ) (Q₀ : ℝ) (paper : Bool := false) : Prop :=
    ∀ {I K : Type} [Fintype I] [Field K] [NumberField K] [Algebra F K] [NeZero (m₀^k)]
    (label : (Fin n → ZMod (m₀^k)) →+ fieldRows Ext.total K)
    (Q : fieldRows Ext.total K)
    (τ₀ : K →ₐ[F] ℂ) (im : F) (him : im^2 = -1)
    (r : I → Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℤ)
    (hr : ∀ w i, ‖(r w i : ℂ)‖ ≤ (m₀:ℝ)),
    let t := baseCoordinates ℂ params good
    let β := Unit
    let R := smoothR m₀
    let J := sectionOrder paper m₀ k
    let N := m₀^k
    let cutoff := ⌈precision 0 m₀ aux * R^((d₀+1:ℕ):ℝ)⌉₊
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    let Ξ := I × ((Fin k → ℤ) ⊕ Finset (Fin k))
    let Λ := Ξ × (Fin k × β)
    let Y := JetIndex d J × FullGrid (Fin n) N
    let idx₀ := globalJetOrder (FullGrid (Fin n) N) d J
    let h₀ := flattenShift n
    let freq := fun (w : Λ) => r w.1.1
    let deg := ((n+1)*(D₀+d'+2)+2)*(cutoff+1)
    let bitsMax := deg*(Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) + w₀ * ⌈Real.logb 2 R⌉₊) + 1 + cutoff/2 + 1
    let Hq := (bitsMax:ℝ)*Real.log 2 + Real.log (max 1
      (Real.exp (((↑(n+1 : ℕ) : ℝ)*(3+Real.log Q₀)+2)*cutoff) * Real.exp ((m₀:ℝ)*R) + 2))
    let letters := BoundedAlphabet (I × (Fin k × β)) k m₀
    let budget := (m₀:ℝ)*R^((a+135:ℕ):ℝ)
    ∀ (family : I → Matrix Y Y K) (U₀ : Matrix Y Y K),
      (∀ w, polynomialRowBits C params good Q label (h₀.symm (.inl ())) (shiftBlock h₀)
        idx₀ cutoff bitsMax D₀ d' Q₀ im ‖shiftDelta (shiftBasisDelta h₀ period t mark) (r w)‖ (family w)) →
    ((1-U₀).rank:ℝ)*R^31 ≤ Fintype.card (JetIndex d J × FullGrid (Fin n) N) * (2*(cc:ℝ)) →
      letterRates p place ((m₀:ℝ)*R^((d₀+2+(62*(g+1)+4)+130:ℕ):ℝ))
        (fun i : Option I => Option.elim i 1 family * U₀) →
    let raw := fun w : Λ => family w.1.1
    ∃ (poly : letters → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) K)
        (bits : letters → ℕ),
    (∀ u, raw (trueIndex u) = shiftedJet (jetIndices d J) idx₀ 1
      (letterCoeff (poly u) ∘ letterCoordinates C Q label (h₀.symm (.inl ())) (shiftBlock h₀) Δ)) ∧
    (∀ u, (poly u).totalDegree ≤ deg) ∧
    jointEnvelope (K := K) (fun z => ∃ u j, (poly u).coeff j = z) Hq ∧
    (∀ (σ : K →+* ℂ) u j, ‖σ ((poly u).coeff j)‖ ≤ Real.exp Hq) ∧
    (∀ u, bits u ≤ bitsMax) ∧
    (∀ u j, ∃ b c : ℤ, (2:K)^(bits u) * (poly u).coeff j =
      (b:K) + (c:K) * algebraMap F K im) ∧
    let s₁ := ⌈R^31⌉₊^2
    ∀ {Cp : Type}
    [NontriviallyNormedField Cp] [CompleteSpace Cp] [IsUltrametricDist Cp] [CharZero Cp] [Algebra F Cp]
    [NormedAlgebra ℚ_[p] Cp]
    (σ : ↥(primesOverFinset place (𝓞 K)) → (K →ₐ[F] Cp))
    (hσ : ∀ w a, ‖σ w a‖ = ‖algebraMap K (receiveField K p place w) a‖)
    {ep : (Fin n → Cp) → Ext.ambientPoints Cp}
    (ctrl : jetControl Ext params good ep C radius rad)
    (log : Ext.points →+ (Fin n → Cp)) (hlog : Ext.normalizedLog p params log) (point : Ext.points)
    (bShift : ↥(primesOverFinset place (𝓞 K)) → Fin n → ZMod N)
    (accept : ↥(primesOverFinset place (𝓞 K)) → FullGrid (Fin n) N → Prop)
    (zero : ep 0 = 0)
    (hmarked : ∀ w x, receivingPoints Ext (σ w) (gridBlock Q label x none) =
      receivingPoints Ext (σ w) (gridBlock 0 label (discShear (bShift w) x) none) +
        ep (((x.1.val : Cp)/N) • log point))
    (add : ∀ a b : Fin n → Cp, ‖a‖ ≤ rad → ‖b‖ ≤ rad → ep (a+b) = ep a + ep b)
    (ultra : ∀ a b : Cp, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hv : ‖log point‖ < rad/2)
    (ry : ∀ w y, accept w y → ∀ j, rowBound Ext C.U C.coord radius
      (receivingPoints Ext (σ w) (gridBlock 0 label y j)))
    (hrad : 0 < radius)
    (rx : ∀ w x, accept w (discShear (bShift w) x) → ∀ j, rowBound Ext C.U C.coord radius
      (receivingPoints Ext (σ w) (gridBlock Q label x j)))
    {e₂ Cinc : ℕ}
    (sel : gridSelection (E := Ext) C Q label place p g s₁ c e₂ height Cinc H₀ G₁)
    (hg : 0 < g)
    (hTor : Fintype.card (Fin n → ZMod N) = N^(2*g))
    (hcg : Fintype.card (Option (Fin n)) * g ≤ c)
    (hfield : (Module.finrank ℚ K:ℝ)+Q484.Division.rootDiscr K ≤ B*(m₀:ℝ)^e₁)
    (W : Fin d → (Unit ⊕ (Option (Fin n) × ρ)) →
      MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) K)
    (he : ∀ t j, (W t j).totalDegree ≤ b₀)
    (hw : jointEnvelope (K := K) (fun z => ∃ t j a, (W t j).coeff a = z) Hw)
    (hwA : ∀ (ψ : K →+* ℂ) t j m, ‖ψ ((W t j).coeff m)‖ ≤ Real.exp Hw)
    (hG : 0 ≤ Hw)
    (hjet : ∀ x, chartKeep C 0 label x → ∀ j,
      algebraicJet (fun t => zeroWordD W t) (MvPolynomial.aeval (zeroTupleCoord C label x)) (MvPolynomial.X j) =
        letterCoordinates C 0 label ((flattenShift n).symm (.inl ())) (shiftBlock (flattenShift n)) Δ x j)
    (Hpoint : ℝ) (hH : 0 ≤ Hpoint)
    (hpoint : ∀ x (hx : chartKeep C 0 label x), jointEnvelope (K := K)
      (fun z => ∃ j u, sectionValue C.U (C.coord u)
        (gridBlock 0 label x j).toMul.left (hx j) = z) Hpoint)
    (q₁ : ℕ)
    (hq₁ : 0 < q₁)
    (ht₁ : 3 * ((((receivingPlaces K place).card + Fintype.card (InfinitePlace K)) *
      Fintype.card (FullGrid (Fin n) N)) * s₁.choose c) < q₁^c)
    (ha₁ : ∀ w x, (Finset.univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ accept w (x + gridTorsionEmbed (Fin n) N a)).card * q₁ ≤
        Fintype.card (Option (Fin n) → Fin n → ZMod N))
    (fw : fullBallApproximation K)
    (hnq : ⌊R^31⌋₊ ≤ q₁) (hP : Hpoint ≤ R^(65:ℝ)) (hprime : ¬p ∣ N),
    let prec := precision α m₀ aux
    let cut := discCutoff bitsMax deg J radius rad (2*prec)
    JetDiscBounds p place σ C Δ h₀ label (log point) bShift m₀ J poly cut ⌊R^31⌋₊ c (2*cc)
      budget prec (prec*R^expo) (prec*R^d₀) raw U₀

theorem cubeStage {F : Type} [Field F] [NumberField F] [Algebra F ℂ] {k n : ℕ}
    {V : AbelianVariety F} {Ext : VectorExtension V}
    {ρ : Type} [Fintype ρ] {base : fieldSource F ⟶ Ext.total}
    (C : RegularChart Ext.total base ρ) (params : Ext.parameters (Fin n)) (good : chartGood params)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin))
    (mark : lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin))
    {exp : lieSpace (ambientBase Ext.total ℂ) (baseOrigin ℂ Ext.origin) →+ fieldRows Ext.total ℂ}
    (hexp : complexExponential Ext exp)
    (Δ : Fin n → Γ(Ext.total.left,C.U) → Γ(Ext.total.left,C.U))
    (hΔ : SectionDirectionsL (E := Ext) C params good Δ)
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 F)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (d₀ g cc : ℕ)
    {seq degs : ℕ → ℕ} (scale : PaperScale seq degs) (hk : 2 ≤ k)
    (height c b₀ e₁ a : ℕ) (α expo B H₀ G₁ radius rad Hw : ℝ)
    (D₀ d' w₀ : ℕ) (Q₀ : ℝ) (hα : 0 < α)
    (hb : 3*(((g:ℝ)+5)*65)+1 ≤ expo) (hr : 0 < rad) (hr1 : rad ≤ 1)
    (hd : k+75 ≤ d₀) (hQ₀ : 1 ≤ Q₀) (ha : d₀+2+(62*(g+1)+4) ≤ a) (paper : Bool := false) :
    ∀ᶠ j in atTop, CubeStage (k := k) C params good period mark Δ p place d₀ g cc (degs j)
      (seq j) height c b₀ e₁ a α expo B H₀ G₁ radius rad Hw D₀ d' w₀ Q₀ paper := by
  filter_upwards [
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop
      (∑ i, ‖shiftBasisDelta (flattenShift n) period (baseCoordinates ℂ params good) mark i‖)),
    scale.m_top.eventually (eventually_ge_atTop 1),
    installed_receiving31 scale hα (by norm_num : (64:ℝ) ≤ 65) ρ k n (Fintype.card (Fin 1 × Letter (Fin n))) p g height c
      b₀ e₁ hb B H₀ G₁ radius rad Hw hr hr1 d₀ D₀ d' w₀ hd Q₀ hQ₀ a ha,
    installed_receiving_paper31 scale hα (by norm_num : (64:ℝ) ≤ 65) ρ k n (Fintype.card (Fin 1 × Letter (Fin n))) p g height c
      b₀ e₁ hb B H₀ G₁ radius rad Hw hr hr1 d₀ D₀ d' w₀ hd Q₀ hQ₀ a ha]
    with j hlarge hm horizon paperHorizon
  unfold CubeStage
  intro I K _ _ _ _ nz label Q τ₀ im him r hr t β R J N cutoff d Ξ Λ Y idx₀ h₀ freq deg bitsMax Hq letters budget
  intro family U₀ hfamily hU hrates Z
  have hp := fun w : Λ => hfamily w.1.1
  have hraw := Q484.Main.relabel_letter_bits_rates place family U₀
    (fun w : Λ => w.1.1) hrates
  let cost := fun w => ‖shiftDelta (shiftBasisDelta h₀ period t mark) (freq w)‖
  obtain ⟨bits,poly,hbits,hZ,hdeg,hc,hdenom⟩ := trueRows (m := seq j) C params good Q label h₀
    J cutoff bitsMax D₀ d' Q₀ im cost Z τ₀ hexp Δ hΔ hp
  have root : (algebraMap F K im)^2 = -1 := by rw [← map_pow,him,map_neg,map_one]
  have hcost (w : Λ) : cost w ≤ (seq j : ℝ)*R := by
    refine (register_delta_bound (D := 1) (m := seq j)
      (shiftBasisDelta h₀ period t mark) (freq w) (hr w.1.1)).trans ?_
    simp only [precision,mul_zero,Real.rpow_zero,mul_one]
    rw [mul_comm (seq j:ℝ)]
    exact mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg _)
  obtain ⟨hcq,hAq⟩ := rowEnvelope poly bits bitsMax (algebraMap F K im) root hbits hdenom
    (((↑(n+1 : ℕ) : ℝ)*(3+Real.log Q₀)+2)*cutoff) (fun u => cost (trueIndex u))
    ((seq j:ℝ)*R) (fun u => hcost (trueIndex u)) hc
  refine ⟨poly,bits,hZ,hdeg,hcq,hAq,hbits,hdenom,?_⟩
  intro s₁ Cp _ _ _ _ _ _ σ hσ ep ctrl log hlog point bShift accept zero hmarked add ultra hv
  intro ry hrad rx e₂ Cinc selection hg hTor hcg hfield W he hw hwA hG hjet Hpoint hH hpoint
  intro q₁ hq₁ ht₁ ha₁ fw hnq hpointSize hprime
  have hJ : 0 < J := sectionOrder_pos paper (seq j) k hm
  have neJet : Nonempty (JetIndex d J) := ⟨⟨fun _ => 0, by simpa [jetDegree] using hJ⟩⟩
  letI := boundedAlphabetFintype (I × Fin k × β) k (seq j)
  cases paper
  · letI : Nonempty (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) (seq j * ⌈smoothR (seq j)⌉₊^(k+65))) := neJet
    exact horizon (A := I) (B' := Fin k × β) place σ hσ ctrl hΔ τ₀ (flattenShift n) Q
      label log hlog point bShift accept zero hmarked add ultra hprime hv ry hrad rx selection hg
      hTor hcg hfield W he hw hwA hG hjet Hpoint hH hpoint q₁ hq₁ ht₁ ha₁ fw hnq
      hpointSize im him Z poly bits hZ hdeg hcq hAq hbits hdenom cc U₀ hU hraw
  · letI : Nonempty (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) (jetOrder (seq j))) := neJet
    exact paperHorizon (A := I) (B' := Fin k × β) place σ hσ ctrl hΔ τ₀ (flattenShift n) Q
      label log hlog point bShift accept zero hmarked add ultra hprime hv ry hrad rx selection hg
      hTor hcg hfield W he hw hwA hG hjet Hpoint hH hpoint q₁ hq₁ ht₁ ha₁ fw hnq
      hpointSize im him Z poly bits hZ hdeg hcq hAq hbits hdenom cc U₀ hU hraw

#print axioms cubeStage
end
end Q484.ChartPhysical
