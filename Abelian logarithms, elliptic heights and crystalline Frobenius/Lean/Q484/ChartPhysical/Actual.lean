import Q484.Upper.RegisterCorrectionBits
import Q484.ChartPhysical.PairUnique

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

variable {I K : Type} [Field K] [NumberField K] {k n m₀ d₀ g cc aux r m : ℕ}
    [NeZero (m₀^k)]
    {Γ E V : Type} [Group Γ] [AddCommGroup E] [DistribMulAction Γ E]
    [AddCommGroup V] [Module ℂ V]
    (label : (Fin n → ZMod (m₀^k)) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, (m₀^k) • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ g : Γ, g • ((m₀^k) • Q) = (m₀^k) • Q)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)

theorem actualLetters {F : Type} [Field F] [NumberField F] [Algebra F K]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 F)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (d₀ g cc aux : ℕ)
    (D : Fin k → Matrix (Fin (Fintype.card (Fin 1 × Letter (Fin n)))) (Fin (Fintype.card (Fin 1 × Letter (Fin n)))) ℂ)
    (idx : Fin r ≃ Fin k × Fin ⌈X m₀^3⌉₊ × Fin (Fintype.card (Fin 1 × Letter (Fin n))))
    (coord : Fin m ≃ ↥(collapsedFull (↥((fullSelectionIndices (Fin k) (Fin ⌈X m₀^3⌉₊ × Fin (Fintype.card (Fin 1 × Letter (Fin n)))))ᶜ)) (Fin k → Fin ⌈X m₀^3⌉₊)) × (Fin k → Letter (Fin n)))
    (active : I → Fin m)
    (S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod (m₀^k)))
    (τ : K →+* ℂ) (ζ : K) (side : ℕ) (P Wmax : ℝ) (ψ : Γ → K →+* ℂ)
    (raw : (I × ((Fin k → ℤ) ⊕ Finset (Fin k))) × (Fin k × Fin ⌈X m₀^3⌉₊) →
      Matrix (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) (m₀ * ⌈smoothR m₀⌉₊^(k+65)) × FullGrid (Fin n) (m₀^k))
        (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) (m₀ * ⌈smoothR m₀⌉₊^(k+65)) × FullGrid (Fin n) (m₀^k)) K)
    (data : registerCorrectionJet (m₀ := m₀) (k := k) label hi ho Q hf period t mark
      p place d₀ g cc aux D idx coord active S τ ζ side P Wmax ψ raw) :
    let β := Fin ⌈X m₀^3⌉₊
    let R := smoothR m₀
    let J := m₀ * ⌈R⌉₊^(k+65)
    let N := m₀^k
    let L := jetOrder m₀
    let cutoff := ⌈precision 0 m₀ aux * R^((d₀+1:ℕ):ℝ)⌉₊
    let δ := (1/2:ℝ)^(cutoff/8)
    let d := Fintype.card (Fin 1 × Letter (Fin n))
    let G := Multiplicative (FullGrid (Fin n) N)
    let e := targetWord k (flattenShift n)
    let Ξ := I × ((Fin k → ℤ) ⊕ Finset (Fin k))
    let P₂ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₂ (Fin k → β)
    let M := fun _ : Fin k => shiftBasisMatrix (flattenShift n) period t mark
    let h := pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter (flattenShift n))
    let q := fun _ : Fin k × β => fun x : G => (shiftQ (flattenShift n) N x).toAdd
    let hq : ∀ a, Function.Bijective (q a) := fun _ => (shiftQ (flattenShift n) N).bijective
    let P₀ := allowedLabels β (S.map (targetEquiv N e).toAddMonoidHom : Set _)
    let X := Subtype P₀ × ((RetainedBox F₁ m₀ L × (Fin k × β → G)) × (Fin k × β → JetIndex d J))
    ∀ (χ₀ : G → G →* Kˣ),
    (∀ (hq : Function.Bijective (fun x => (shiftQ (flattenShift n) N x).toAdd))
        (u : Fin d → ℤ) (y : G),
      τ (globalShiftChar χ₀ (fun x => (shiftQ (flattenShift n) N x).toAdd) hq
        (fun j => (u j : ZMod N)) y : K) = Complex.exp (2 * Real.pi * Complex.I *
          (gridCharacterResidue (shiftMark (shiftBaseMark (flattenShift n)) u)
            (shiftFreq (shiftBaseFreq (flattenShift n)) u) y.toAdd).val / N)) →
    ∃ w : ↥(allSelections (Fin k) (β × Fin d)) → P₂ ⊕ (Fin k → β) → K,
    (∀ τ : K →+* ℂ, ∀ c j, τ (w c j) = expandMatrix (fullSelectionIndices (Fin k) (β × Fin d))
      (fullDirectionMatrix β (pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter (flattenShift n)))) c j) ∧
    (∀ i j, ((1 : ℕ) : K) * w i j ∈ (integralClosure ℤ K).toSubring) ∧
    (∀ ψ' : K →+* ℂ, ∀ i j, ‖ψ' (w i j)‖ ≤ 1) ∧
    let A := letterBlocks (G := G) P₀ F₁ m₀ L J
      (fun l : Ξ => l.2) towerSign raw w (fun _ : Fin k × β => χ₀) ζ q
    (Fintype.card X ≤ 2^(auxU k m₀/2) →
    (∀ a : ℕ, d₀+2+(62*(g+1)+4) ≤ a →
    let budget := (m₀:ℝ)*R^((a+135:ℕ):ℝ)
    ∃ corr : Matrix X X K,
    ∃ U₀ : Matrix (JetIndex d J × FullGrid (Fin n) N) (JetIndex d J × FullGrid (Fin n) N) K,
      corr = globalBlocks (fun _ : Subtype P₀ =>
        globalShiftJointField (G := G) (RetainedBox F₁ m₀ L) (fun _ : Fin k × β => U₀)) ∧
      ((1-U₀).rank:ℝ)*R^31 ≤ Fintype.card (JetIndex d J × FullGrid (Fin n) N) * (2*(cc:ℝ)) ∧
      letterRates p place ((m₀:ℝ)*R^((d₀+2+(62*(g+1)+4)+130:ℕ):ℝ))
        (fun i : Option (Ξ × (Fin k × β)) => Option.elim i 1 raw * U₀) ∧
      (∀ {n' l' : ℕ} (x : ℝ) (digits : Fin (n'*l') × Bool → ℤ → List (Option (Ξ × (Fin k × β)))),
        (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n') (l := l') x (fun i => Option.elim i 1 raw * U₀)
          digits ((m₀:ℝ)*R^((d₀+2+(62*(g+1)+4)+130:ℕ):ℝ))
          ((2:ℝ)^((m₀:ℝ)*R^((d₀+2+(62*(g+1)+4)+130:ℕ):ℝ))))) ∧
      ((1-corr).rank:ℝ)*R^29 ≤ Fintype.card X * (8*(cc:ℝ)) ∧
      letterRates p place budget (fun i => A i * corr) ∧
      MaskCertificates (G := G) P₀ F₁ m₀ L J
        (towerLetter (fun t₁ => activeEmbedding idx (targetGridKey e coord (active t₁))))
        towerSign raw w (fun _ : Fin k × β => χ₀) ζ q corr k ((2:ℝ)^budget)
        (2*(budget*Real.log 2)) ∧
      ∀ {n' l' : ℕ} (x : ℝ) (digits : Fin (n'*l') × Bool → ℤ → List Ξ),
        (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n') (l := l') x (fun i => A i * corr) digits budget ((2:ℝ)^budget))) ∧
    (0 < Fintype.card X → ∀ {P₁ Y₁ : Type} [DecidableEq P₁] [Fintype Y₁] [DecidableEq Y₁]
    {H₁ : ℕ}
    (orb : RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) → Multiplicative S) ≃ P₁ × Y₁)
    (row : (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × (Fin k × β → JetIndex d J × G)) × P₁ ≃ Fin H₁)
    (col : (Fin k → Fin N) × ((((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × ((Fin k × β → JetIndex d J) ×
      (Fin (r-k) → Fin N))) × P₁) ≃ Fin H₁),
    let χ := fun _ : Fin k × β => χ₀
    let W := (Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N)
    let fr := fun p => globalRegister q hq idx (uniformPick (activeEmbedding idx (targetGridKey e coord p))) J
    let rows := multiJointRows (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) (Fin k × β) G d J
    let E₀ := ((Equiv.refl (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))))).prodCongr rows).trans (globalPassiveRow (targetGridLabels e S β) orb row)
    let E₁ := passiveEquiv (spectatorEquiv orb (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)) col
    let U := jointMatrix (fun a => simplexSampleU τ (χ a) J (M a.1) (q a))
    let V := jointMatrix (fun a => simplexSampleD τ (χ a) J (D a.1) (q a))
    let u := fun p => coordinatePhase (gridCoefficient (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) (targetGridEmbedding e coord)
        (globalLabelValue S coord) (globalDirectionValue M h e coord) (globalBothRest M h S))
        (uniformGridOffset e coord idx p J) (targetGridEmbedding e coord p)
    let ideal : I → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X ℂ := fun t l => passiveTransport E₀ E₁ (globalPassiveCore (fr (active t)) row col U) *
      selectionAlphabet N Finset.univ (u (active t)) (spectatorAction (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)
        (labelAction (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L)) l *
      passiveTransport E₁ E₀ (globalPassiveCore (fr (active t)) row col V.transpose).transpose

    physicalOutput X I k K m₀ d₀ R δ τ (fun a l => A (a,l)) ideal)) := by
  intro β R J N L cutoff δ d G e Ξ P₂ F₁ M h q hq P₀ X χ₀ hpair
  obtain ⟨χ',_,_,hpair',w,hw,hint,hall,A,hA,_,_,hrest⟩ := data
  have hχ : χ' = χ₀ := pairUnique (n := n) (N := N) τ hpair' hpair
  subst χ'
  have heq : A = letterBlocks (G := G) P₀ F₁ m₀ L J
      (fun l : Ξ => l.2) towerSign raw w (fun _ : Fin k × β => χ₀) ζ q := by
    rw [hA]
    funext l
    rcases l with ⟨a,z | s⟩ <;> rfl
  rw [heq] at hrest
  exact ⟨w,hw,hint,hall,hrest⟩

end
end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.actualLetters
