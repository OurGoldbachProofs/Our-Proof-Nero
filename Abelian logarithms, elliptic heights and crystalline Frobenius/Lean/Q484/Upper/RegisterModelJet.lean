import Q484.Local.RegisterPhysicalResultJet
import Q484.Upper.PhysicalCertificates
import Q484.PositiveSection.LetterRates
import Q484.PositiveSection.RegisterPhysicalRaise
import Q484.Main.RegisterBoxes
import Q484.PositiveSection.RegisterPhysicalInput
namespace Q484.PositiveSection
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

def registerModelJet {F : Type} [Field F] [NumberField F] [Algebra F K]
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
        (JetIndex (Fintype.card (Fin 1 × Letter (Fin n))) (m₀ * ⌈smoothR m₀⌉₊^(k+65)) × FullGrid (Fin n) (m₀^k)) K) : Prop :=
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
    ∃ χ₀ : G → G →* Kˣ, Function.Injective χ₀ ∧
    (∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b) ∧
    ∃ w : ↥(allSelections (Fin k) (β × Fin d)) → P₂ ⊕ (Fin k → β) → K,
    (∀ i j, ((1 : ℕ) : K) * w i j ∈ (integralClosure ℤ K).toSubring) ∧
    (∀ ψ' : K →+* ℂ, ∀ i j, ‖ψ' (w i j)‖ ≤ 1) ∧
    ∃ A : Ξ → Matrix X X K,
    A = letterBlocks (G := G) P₀ F₁ m₀ L J
      (towerLetter (fun t₁ => activeEmbedding idx (targetGridKey e coord (active t₁))))
      towerSign raw w (fun _ : Fin k × β => χ₀) ζ q ∧
    PhysicalCertificates (G := G) P₀ F₁ m₀ L J
      (towerLetter (fun t₁ => activeEmbedding idx (targetGridKey e coord (active t₁))))
      towerSign raw w (fun _ : Fin k × β => χ₀) ζ q k ∧
    (∀ g₀ : Γ,
      let Sg := S.map (globalOrdered label hi ho Q hf k g₀).toAddEquiv.toAddMonoidHom
      BoxStageInput (m := m₀) (J := L) (J₀ := J) (G := G) (k := r)
        e Sg P₀ (ψ g₀) M h side ⌈R⌉₊ ((2:ℝ)^(-3*P)) A Wmax) ∧
    (Fintype.card X ≤ 2^(auxU k m₀/2) →
    (∀ a : ℕ, d₀+2+(62*(g+1)+4) ≤ a →
    let budget := (m₀:ℝ)*R^((a+135:ℕ):ℝ)
    ∃ corr : Matrix X X K,
      ((1-corr).rank:ℝ)*R^29 ≤ Fintype.card X * (8*(cc:ℝ)) ∧
      letterRates p place budget (fun i => A i * corr) ∧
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

    physicalOutput X I k K m₀ d₀ R δ τ (fun a l => A (a,l)) ideal))


theorem registerModelOfJet {F : Type} [Field F] [NumberField F] [Algebra F K]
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
    (hζ : ζ ^ (m₀^k) = 1)
    (data : registerPhysicalResultJet (m₀ := m₀) (k := k) label hi ho Q hf period t mark p place
      d₀ g cc aux D idx coord active S τ ζ side P Wmax ψ raw) :
    registerModelJet (m₀ := m₀) (k := k) label hi ho Q hf period t mark p place
      d₀ g cc aux D idx coord active S τ ζ side P Wmax ψ raw := by
  unfold registerModelJet
  intro β R J N L cutoff δ d G e Ξ P₂ F₁ M h q hq P₀ X
  obtain ⟨χ,hχ,hχmul,w,hden,hall,A,hA,hbox,hrest⟩ := data
  refine ⟨χ,hχ,hχmul,w,hden,hall,A,hA,?_,hbox,hrest⟩
  exact physicalCertificates (G := G) P₀ F₁ m₀ L J
    (towerLetter (fun t₁ => activeEmbedding idx (targetGridKey e coord (active t₁))))
    towerSign raw w (fun _ : Fin k × β => χ) ζ q k towerSign_eq hden hall (fun _ => hχ) hζ

end
end Q484.PositiveSection

