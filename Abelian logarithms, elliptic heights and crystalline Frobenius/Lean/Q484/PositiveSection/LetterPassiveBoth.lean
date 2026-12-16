import Q484.PositiveSection.LetterPassiveLeft
import Q484.PositiveSection.LetterPassiveRight
import Q484.Smooth.GlobalPhysicalPassive

import Q484.PositiveSection.LetterPassiveProduct
import Q484.PositiveSection.LetterIdealMask
namespace Q484.PositiveSection
open Q484.Stopping
open Q484.Smooth Q484.Compression Q484.Corners Q484.Upper
open scoped Classical NumberField
noncomputable section
set_option Elab.async false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {β κ G K : Type} [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]
    [Group G] [Fintype G] [DecidableEq G] [Field K] [NumberField K]
    {N d k m r : ℕ} [NeZero N]
variable (M : Fin k → Matrix (Fin d) (Fin d) ℂ) (h : (Fin k → Fin d) → ℂ)
    (e : (Fin k → Fin d) ≃ κ) (S : AddSubgroup (κ → ZMod N)) (coord : Fin m ≃ ↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) × κ)
    (idx : Fin r ≃ Fin k × β × Fin d) (p : Fin m)


theorem letterPassiveBoth (τ : K →+* ℂ) (hd : 0 < d) (m₀ L J : ℕ)
    (v : (↥(allSelections (Fin k) (β × Fin d))) → ((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) ⊕ (Fin k → β)) → K) (hv : ∀ c j, τ (v c j) = (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h)) c j)
    (ζ : K) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ a, Function.Bijective (q a))
    (χ : Fin k × β → G → G →* Kˣ) (hχ : ∀ a, Function.Injective (χ a))
    (D : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, D a * M a = 1)
    {B H : ℝ} (hB : 1 ≤ B) (hM : ∀ a i j, ‖M a i j‖ ≤ B)
    (hD : ∀ a i j, ‖D a i j‖ ≤ B) (hH : 0 ≤ H)
    (hr : 1 + d * (B * (N + (N : ℝ) * J)) ≤ Real.exp H)
    (hJ : 0 < J) {P₁ Y₁ : Type} [DecidableEq P₁] [Fintype Y₁] [DecidableEq Y₁]
    {H₁ : ℕ}
    (orb : RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) → Multiplicative S) ≃ P₁ × Y₁)
    (row : (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × (Fin k × β → JetIndex d J × G)) × P₁ ≃ Fin H₁)
    (col : (Fin k → Fin N) × ((((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × ((Fin k × β → JetIndex d J) ×
      (Fin (r-k) → Fin N))) × P₁) ≃ Fin H₁)
    (hdv : ∀ i j, v i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ 1)
    (hz : ζ ^ N = 1) {z : ℝ} (hz₁ : 1 ≤ z)
    (hcost : ∀ f : ℕ, f ≤ (J^d*N^d)^Fintype.card (Fin k × β) →
      (f:ℝ)*(Real.exp ((J:ℝ)*H)^Fintype.card (Fin k × β) * simplexLoss d J B^Fintype.card (Fin k × β)) ≤ z)
    (hmask : let T := L+((collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β))).card*(m₀-1)
      (T:ℝ)*(1+(Fintype.card ((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) ⊕ (Fin k → β)):ℝ)*
        (Fintype.card (↥(allSelections (Fin k) (β × Fin d)))*(Real.exp H)^Fintype.card (Fin k × β)))^T ≤ z) :
    let W := (Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N)
    let fr := globalRegister q hq idx (uniformPick (activeEmbedding idx (targetGridKey e coord p))) J
    let rows := multiJointRows (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) (Fin k × β) G d J
    let E₀ := ((Equiv.refl (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))))).prodCongr rows).trans (globalPassiveRow (targetGridLabels e S β) orb row)
    let E₁ := passiveEquiv (spectatorEquiv orb (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)) col
    let U := jointMatrix (fun a => simplexSampleU τ (χ a) J (M a.1) (q a))
    let V := jointMatrix (fun a => simplexSampleD τ (χ a) J (D a.1) (q a))
    let u := coordinatePhase (gridCoefficient (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) (targetGridEmbedding e coord)
        (globalLabelValue S coord) (globalDirectionValue M h e coord) (globalBothRest M h S))
        (uniformGridOffset e coord idx p J) (targetGridEmbedding e coord p)
    let x := (Fintype.card (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × ((Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) × (Fin k × β → JetIndex d J × G))) : ℝ)
    ∀ l i j, ‖(passiveTransport E₀ E₁ (globalPassiveCore fr row col U) *
      selectionAlphabet N Finset.univ u (spectatorAction (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W) (labelAction (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L)) l *
      passiveTransport E₁ E₀ (globalPassiveCore fr row col V.transpose).transpose) i j‖ ≤ max z (x*((x*(z*z))*z)) := by
  intro W fr rows E₀ E₁ U V u x l i j
  cases l with
  | inl f =>
    exact (letterPassiveLeft M h e S coord idx p τ hd m₀ L J q hq χ hχ D hDM hB hM hD hH hr
      orb row col f hcost i j).trans (le_max_left _ _)
  | inr s =>
    exact (letterPassiveRight M h e S coord idx p τ hd m₀ L J v hv ζ hζ q hq χ hχ D hDM hB hM hD
      hH hr hJ orb row col s hdv hall hz hz₁ hcost hmask i j).trans (le_max_right _ _)

end
end Q484.PositiveSection



#print axioms Q484.PositiveSection.letterPassiveBoth

