import Q484.PositiveSection.RegisterPhysicalDirect
import Q484.Local.RegisterPhysicalRates
import Q484.Local.RegisterPhysicalResultRate
import Q484.PositiveSection.RegisterPhysicalResult
import Q484.PositiveSection.RegisterPhysicalWordData
import Q484.PositiveSection.RegisterPhysicalRaise
import Q484.PositiveSection.RegisterPhysicalShift
import Q484.PositiveSection.RegisterPhysicalConstants
import Q484.PositiveSection.RegisterPhysicalBound
import Q484.PositiveSection.RegisterPhysicalCore
namespace Q484.PositiveSection
open Q484.FourierCut Q484.Criterion Q484.Tensor Q484.Scales Q484.MovingCompare
open Q484.Upper Q484.Smooth Q484.Stopping Q484.Main Q484.Corners Q484.Compression Q484.Readout Q484.Arch
open scoped Classical Fin.CommRing NumberField
noncomputable section
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 40000
set_option pp.maxSteps 1500
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

theorem raiseLetterRates {K F S Y : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra F K] {p : ℕ} [Fact p.Prime] {place : Ideal (𝓞 F)}
    [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})] {R : ℝ}
    (m a b : ℕ) (hR : 1 ≤ R) (hab : a ≤ b) (A : S → Matrix Y Y K)
    (h : letterRates p place ((m : ℝ)*R^((a+135 : ℕ) : ℝ)) A) :
    letterRates p place ((m : ℝ)*R^((b+135 : ℕ) : ℝ)) A := by
  have hle : (m : ℝ)*R^((a+135 : ℕ) : ℝ) ≤ (m : ℝ)*R^((b+135 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR
    (Nat.cast_le.mpr (Nat.add_le_add_right hab 135))) (Nat.cast_nonneg m)
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
  obtain ⟨hz,harch,J,hJ,hcost,hclear⟩ := h
  exact ⟨fun v i j k => (hz v i j k).trans hpow, fun σ i j k => (harch σ i j k).trans hpow,
    J,hJ,hcost.trans (mul_le_mul_of_nonneg_right hle (Real.log_nonneg (by norm_num))),hclear⟩

variable {I K : Type} [Field K] [NumberField K] {k n m₀ d₀ g cc aux r m : ℕ}
    [NeZero (m₀^k)]
    {F E V : Type} [Field F] [Algebra F K] [AddCommGroup E] [DistribMulAction (K ≃ₐ[F] K) E]
    [AddCommGroup V] [Module ℂ V]
    (label : (Fin n → ZMod (m₀^k)) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, (m₀^k) • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : (K ≃ₐ[F] K), g • ((m₀^k) • Q) = (m₀^k) • Q)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)

theorem registerPhysicalRate [NumberField F] (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 F))
    [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})] {B : ℝ}
    (D : Fin k → Matrix (Fin (Fintype.card (Fin 1 × Letter (Fin n)))) (Fin (Fintype.card (Fin 1 × Letter (Fin n)))) ℂ)
    (hDM : ∀ a, D a * shiftBasisMatrix (flattenShift n) period t mark = 1)
    (hM : ∀ i j, ‖shiftBasisMatrix (flattenShift n) period t mark i j‖ ≤ B)
    (hD : ∀ a i j, ‖D a i j‖ ≤ B)
    (atWord : RegisterPhysicalDirect m₀ k d₀ g cc n)
    (atRate : RegisterPhysicalRates m₀ k d₀ g n)
    (atPhys : physicalInput k (Fintype.card (Fin 1 × Letter (Fin n))) d₀ m₀ aux B)
    (atBound : RegisterBound (Fintype.card (Fin 1 × Letter (Fin n))) d₀ m₀ B)
    (idx : Fin r ≃ Fin k × Fin ⌈X m₀^3⌉₊ × Fin (Fintype.card (Fin 1 × Letter (Fin n))))
    (coord : Fin m ≃ ↥(collapsedFull (↥((fullSelectionIndices (Fin k) (Fin ⌈X m₀^3⌉₊ × Fin (Fintype.card (Fin 1 × Letter (Fin n)))))ᶜ)) (Fin k → Fin ⌈X m₀^3⌉₊)) × (Fin k → Letter (Fin n)))
    (active : I → Fin m)
    (S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod (m₀^k)))
    (τ : K →+* ℂ) (ζ : K) (side : ℕ) (P Wmax : ℝ) (ψ : (K ≃ₐ[F] K) → K →+* ℂ)
    (hz : ζ^(m₀^k) = 1) (hζ : τ ζ = Complex.exp (2 * Real.pi * Complex.I / (m₀^k:ℕ)))
    (hm : 0 < m) (hR : 1 ≤ smoothR m₀) (bad : ℕ)
    (hb : bad * ⌊smoothR m₀⌋₊^40 ≤ 2 * Fintype.card (FullGrid (Fin n) (m₀^k))) :
    let β := Fin ⌈X m₀^3⌉₊
    let R := smoothR m₀
    let J := m₀ * ⌈R⌉₊^(k+65)
    let N := m₀^k
    let L := jetOrder m₀
    let cutoff := ⌈precision 0 m₀ aux * R^((d₀+1:ℕ):ℝ)⌉₊
    let ε := (1/2:ℝ)^(cutoff/4)
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    let e := targetWord k (flattenShift n)
    let slot := fun t₁ => activeEmbedding idx (targetGridKey e coord (active t₁))
    let Ξ := I × ((Fin k → ℤ) ⊕ Finset (Fin k))
    let Y := JetIndex d J × FullGrid (Fin n) N
    let Λ := Ξ × (Fin k × β)
    let budget := (m₀:ℝ)*R^((d₀+2+(62*(g+1)+4)+130:ℕ):ℝ)
    0 < J →
    ∀ (raw : Λ → Matrix Y Y K) (U₀ : Matrix Y Y K),
      registerBoxes label hi ho Q hf period t mark m₀ L S τ ζ slot J side R P Wmax ψ raw →
      (∀ w, ∀ σ : K ≃ₐ[F] K, ∃ M₀ E₀ : Matrix Y Y ℂ,
        (raw w).map (τ.comp σ.toRingEquiv.toRingHom) =
        shiftedJet (jetIndices d J) (globalJetOrder (FullGrid (Fin n) N) d J) 1
          (fun x => physicalJet (N := N) (flattenShift n) period t mark
            (fun i => -towerShift slot m₀ w.1 (idx.symm (w.2.1,w.2.2,i)))
            (fullGridPerm label hi ho Q hf σ x)) + M₀ + E₀ ∧
        M₀.rank ≤ bad * (jetIndices d J).card ∧ ∀ y x, ‖E₀ y x‖ ≤ ε) →
      ((1-U₀).rank:ℝ)*R^31 ≤ Fintype.card Y * (2*(cc:ℝ)) →
      letterRates p place budget (fun i : Option Λ => Option.elim i 1 raw * U₀) →
      (∀ {n' l' : ℕ} (x : ℝ) (digits : Fin (n'*l') × Bool → ℤ → List (Option Λ)),
        (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n') (l := l') x (fun i => Option.elim i 1 raw * U₀)
          digits budget ((2:ℝ)^budget))) →
      registerPhysicalResultRate label hi ho Q hf period t mark p place d₀ g cc aux D idx coord active S τ ζ side P Wmax ψ := by
  intro β R J N L cutoff ε d e slot Ξ Y Λ budget hJ raw U₀ boxes approx hU hrate hw
  obtain ⟨χ₀,hinj,hmul,hpair,w,hv,hint,hall,hbox⟩ := boxes
  unfold registerPhysicalResultRate
  intro β' R' J' N' L' cutoff' δ d' G e' Ξ' P₂ F₁ M h q hq P₀ X
  let χ := fun _ : Fin k × β => χ₀
  let A := letterBlocks (G := G) P₀ F₁ m₀ L J (towerLetter slot) towerSign raw w χ ζ q
  refine ⟨χ₀,hinj,A,hbox,?_⟩
  intro hcard
  constructor
  · intro a ha
    obtain ⟨hrank,hwords⟩ := atWord S slot raw U₀ χ₀ ζ w hinj hz hint hall hcard hU hw
    let corr := globalBlocks (fun _ : Subtype P₀ =>
      globalShiftJointField (G := G) (RetainedBox F₁ m₀ L) (fun _ : Fin k × β => U₀))
    have hsmall := atRate p place S slot raw U₀ χ₀ ζ w hinj hz hint hall hcard hrate
    refine ⟨corr,hrank,?_,?_⟩
    · exact raiseLetterRates m₀ (d₀+2+(62*(g+1)+4)) a hR ha (fun i => A i * corr) hsmall
    intro n' l' x digits hlen
    exact registerWordRaiseAt (n := n') (l := l') (X := X) (Z := fun i => A i * corr)
      m₀ (d₀+2+(62*(g+1)+4)) a hR ha (hwords (n' := n') (l' := l') x digits hlen)
  intro hpos P₁ Y₁ _ _ _ H₁ orb row col χ' W fr rows E₀ E₁ U V u ideal
  have hvint (i j) : w i j ∈ (integralClosure ℤ K).toSubring := by
    simpa only [Nat.cast_one, one_mul] using hint i j
  have hbad : bad * ⌊R⌋₊^40 ≤ 2 * Fintype.card G := by
    rw [Fintype.card_congr (Multiplicative.toAdd : G ≃ FullGrid (Fin n) N)]
    exact hb
  have root := registerPhysicalRoot N τ ζ hζ
  exact registerPhysicalCore atPhys atBound M h e S coord idx τ w (hv τ) ζ root q hq χ (fun _ => hinj) D hDM
    (fun _ => hM) hD hJ orb row col hvint hall hz hm hbad
    (fun _ x y => (shiftQ (flattenShift n) N).map_mul x y) (fun _ => hmul)
    active hcard hpos raw
    (registerPhysicalShift label hi ho Q hf (flattenShift n) period t mark τ m₀ J bad ε idx slot
      raw approx χ₀ hpair hq)

end
end Q484.PositiveSection
#print axioms Q484.PositiveSection.registerPhysicalRate
