import Q484.PositiveSection.LetterPassiveBoth
import Q484.PositiveSection.LetterPassiveScale
import Q484.PositiveSection.LetterPassiveCard
namespace Q484.PositiveSection
open Q484.Stopping Q484.Smooth Q484.Compression Q484.Corners Q484.Upper Q484.Scales Filter
open scoped Classical NumberField
set_option Elab.async false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem letterPassiveInstalled {seq aux : ℕ → ℕ} (scale : PaperScale seq aux) {k d d₀ : ℕ}
    (hk : 0 < k) (hd : 0 < d) (hd₀ : k+75 ≤ d₀) {B : ℝ} (hB : 1 ≤ B) :
    ∀ᶠ a in atTop, let m₀ := seq a
    let β := Fin ⌈X m₀ ^ 3⌉₊
    let R := smoothR m₀
    let J := m₀ * ⌈R⌉₊^(k+65)
    let N := m₀^k
    let L := jetOrder m₀
    let z := (2:ℝ)^((m₀:ℝ)*R^(k+70))
    ∀ {κ G K : Type} [Fintype κ] [DecidableEq κ]
    [Group G] [Fintype G] [DecidableEq G] [Field K] [NumberField K]
    {m r : ℕ} [NeZero N]
    (M : Fin k → Matrix (Fin d) (Fin d) ℂ) (h : (Fin k → Fin d) → ℂ)
    (e : (Fin k → Fin d) ≃ κ) (S : AddSubgroup (κ → ZMod N)) (coord : Fin m ≃ ↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) × κ)
    (idx : Fin r ≃ Fin k × β × Fin d)


    (τ : K →+* ℂ)
    (v : (↥(allSelections (Fin k) (β × Fin d))) → ((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) ⊕ (Fin k → β)) → K) (hv : ∀ c j, τ (v c j) = (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h)) c j)
    (ζ : K) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ a, Function.Bijective (q a))
    (χ : Fin k × β → G → G →* Kˣ) (hχ : ∀ a, Function.Injective (χ a))
    (D : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, D a * M a = 1)
    (hM : ∀ a i j, ‖M a i j‖ ≤ B)
    (hD : ∀ a i j, ‖D a i j‖ ≤ B)
    (hJ : 0 < J) {P₁ Y₁ : Type} [DecidableEq P₁] [Fintype Y₁] [DecidableEq Y₁]
    {H₁ : ℕ}
    (orb : RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) → Multiplicative S) ≃ P₁ × Y₁)
    (row : (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × (Fin k × β → JetIndex d J × G)) × P₁ ≃ Fin H₁)
    (col : (Fin k → Fin N) × ((((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × ((Fin k × β → JetIndex d J) ×
      (Fin (r-k) → Fin N))) × P₁) ≃ Fin H₁)
    (hdv : ∀ i j, v i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ 1)
    (hz : ζ ^ N = 1) {I : Type} (active : I → Fin m),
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
    let X₀ := (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) × ((RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (Fin k × β → G)) × (Fin k × β → JetIndex d J))
    let x := (Fintype.card X₀:ℝ)
    Fintype.card X₀ ≤ 2^(auxU k m₀/2) →
    1 ≤ max z (x*((x*(z*z))*z)) ∧
    max z (x*((x*(z*z))*z))+1 ≤ (2:ℝ)^((m₀:ℝ)*R^(d₀-1)) ∧
    ∀ t l i j, ‖(passiveTransport E₀ E₁ (globalPassiveCore (fr (active t)) row col U) *
      selectionAlphabet N Finset.univ (u (active t)) (spectatorAction (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W) (labelAction (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L)) l *
      passiveTransport E₁ E₀ (globalPassiveCore (fr (active t)) row col V.transpose).transpose) i j‖ ≤ max z (x*((x*(z*z))*z)) := by
  filter_upwards [letterPassiveScale scale hk d d₀ hd₀ hB, letterPassiveCard scale hk d] with a hh hc
  intro m₀ β R J N L z κ G K _ _ _ _ _ _ _ m r _ M h e S coord idx τ v hv ζ hζ q hq χ hχ
    D hDM hM hD hJ P₁ Y₁ _ _ _ H₁ orb row col hdv hall hz I active W fr rows E₀ E₁ U V u X₀ x hx
  obtain ⟨hz₁,hr,hcost,hmask,habs⟩ := hh
  refine ⟨hz₁.trans (le_max_left _ _), habs x (Nat.cast_nonneg _) (by unfold x; exact_mod_cast hx), ?_⟩
  intro t l i j
  have hp := letterPassiveBoth M h e S coord idx (active t) τ hd m₀ L J v hv ζ hζ q hq χ hχ D
    hDM hB hM hD (sq_nonneg R) hr hJ orb row col hdv hall hz hz₁ hcost
    (hmask _ _ _ hc.1 hc.2 ((Finset.card_le_univ _).trans hc.2)) l i j
  refine hp.trans_eq ?_
  unfold x X₀ z R m₀
  simp only [Fintype.card_prod, Fintype.card_fun, mul_pow, Nat.cast_mul]
  ring_nf

end Q484.PositiveSection
#print axioms Q484.PositiveSection.letterPassiveInstalled
