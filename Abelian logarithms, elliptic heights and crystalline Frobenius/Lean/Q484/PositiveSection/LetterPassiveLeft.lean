import Q484.Smooth.GlobalCouplingUniform
import Q484.Smooth.GlobalPhysicalPassive

import Q484.Smooth.GlobalShiftMainBound
import Q484.Smooth.GlobalBoxesCard
import Q484.Stopping.TargetPassive

namespace Q484.PositiveSection
open Q484.Smooth Q484.Compression Q484.Corners Q484.Upper Q484.Stopping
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
theorem letterPassiveLeft (τ : K →+* ℂ) (_hd : 0 < d) (m₀ L J : ℕ)
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ a, Function.Bijective (q a))
    (χ : Fin k × β → G → G →* Kˣ) (hχ : ∀ a, Function.Injective (χ a))
    (D : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, D a * M a = 1)
    {B H : ℝ} (hB : 1 ≤ B) (hM : ∀ a i j, ‖M a i j‖ ≤ B)
    (hD : ∀ a i j, ‖D a i j‖ ≤ B) (hH : 0 ≤ H)
    (hr : 1 + d * (B * (N + (N : ℝ) * J)) ≤ Real.exp H)
    {P₁ Y₁ : Type} [DecidableEq P₁] [Fintype Y₁] [DecidableEq Y₁]
    {H₁ : ℕ}
    (orb : RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) → Multiplicative S) ≃ P₁ × Y₁)
    (row : ((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) → ZMod N) × (Fin k × β → JetIndex d J × G)) × P₁ ≃ Fin H₁)
    (col : (Fin k → Fin N) × (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) → ZMod N) × ((Fin k × β → JetIndex d J) ×
      (Fin (r-k) → Fin N))) × P₁) ≃ Fin H₁)
    (u₀ : Fin k → ℤ) {bound : ℝ}
    (hcost : ∀ f : ℕ, f ≤ (J^d*N^d)^Fintype.card (Fin k × β) →
      (f:ℝ) * (Real.exp ((J:ℝ)*H)^Fintype.card (Fin k × β) *
        simplexLoss d J B ^ Fintype.card (Fin k × β)) ≤ bound) :
    let W := (Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N)
    let fr := globalRegister q hq idx (uniformPick (activeEmbedding idx (targetGridKey e coord p))) J
    let rows := multiJointRows (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) (Fin k × β) G d J
    let E₀ := ((Equiv.refl (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))))).prodCongr rows).trans (globalPassiveRow (targetGridLabels e S β) orb row)
    let E₁ := passiveEquiv (spectatorEquiv orb ((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) → ZMod N) × W)) col
    let U := jointMatrix (fun a => simplexSampleU τ (χ a) J (M a.1) (q a))
    let V := jointMatrix (fun a => simplexSampleD τ (χ a) J (D a.1) (q a))
    let u := coordinatePhase (gridCoefficient (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) (targetGridEmbedding e coord)
        (globalLabelValue S coord) (globalDirectionValue M h e coord) (globalBothRest M h S))
        (uniformGridOffset e coord idx p J) (targetGridEmbedding e coord p)
    ∀ i j, ‖(passiveTransport E₀ E₁ (globalPassiveCore fr row col U) *
      selectionAlphabet N Finset.univ u (spectatorAction ((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) → ZMod N) × W) (labelAction (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L)) (Sum.inl u₀) *
      passiveTransport E₁ E₀ (globalPassiveCore fr row col V.transpose).transpose) i j‖ ≤ bound := by
  intro W fr rows E₀ E₁ U V u i j
  have hs (a : Fin k × β) := simplexSamplePair τ (χ a) J (M a.1) (D a.1) (q a)
    (hχ a) (hDM a.1) hB (hM a.1) (hD a.1) hH hr
  have hb : 0 ≤ B := zero_le_one.trans hB
  have hU : ∀ x y, ‖U x y‖ ≤ Real.exp ((J:ℝ)*H)^Fintype.card (Fin k × β) :=
    jointMatrix_bound _ (fun a => (hs a).2.2.1)
  have hV : ∀ x y, ‖V x y‖ ≤ simplexLoss d J B ^ Fintype.card (Fin k × β) :=
    jointMatrix_bound _ (fun a => (hs a).2.2.2.1)
  have hcard : Fintype.card (Fin k × β → JetIndex d J × G) ≤
      (J^d*N^d)^Fintype.card (Fin k × β) := by
    cases isEmpty_or_nonempty (Fin k × β) with
    | inl he => simp [Fintype.card_fun]
    | inr he =>
      obtain ⟨a⟩ := he
      have hg : Fintype.card G = N ^ d := by
        rw [Fintype.card_congr (Equiv.ofBijective (q a) (hq a)), Fintype.card_fun,
          ZMod.card, Fintype.card_fin]
      rw [Fintype.card_fun, Fintype.card_prod (JetIndex d J) G, hg]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (jetIndex_card_le_pow d J)) _
  refine le_trans ?_ (hcost _ hcard)
  exact globalPassiveShift_bound (B := Real.exp ((J:ℝ)*H)^Fintype.card (Fin k × β))
    (C := simplexLoss d J B ^ Fintype.card (Fin k × β))
    (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L (targetGridLabels e S β) fr orb row col rows U V
    Finset.univ u u₀ (by positivity) (by unfold simplexLoss; positivity) hU hV i j

end
end Q484.PositiveSection

#print axioms Q484.PositiveSection.letterPassiveLeft


