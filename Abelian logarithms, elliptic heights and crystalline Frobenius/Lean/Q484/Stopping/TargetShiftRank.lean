import Q484.Smooth.GlobalCouplingUniform
import Q484.Smooth.GlobalPhysicalPassive
import Q484.Smooth.GlobalShiftUniformIdeal
import Q484.Stopping.TargetShift19

namespace Q484.Stopping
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





theorem target_shift_rank (τ : K →+* ℂ) (m₀ L J : ℕ)
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ a, Function.Bijective (q a))
    (χ : Fin k × β → G → G →* Kˣ) (hχ : ∀ a, Function.Injective (χ a))
    (D : Fin k → Matrix (Fin d) (Fin d) ℂ)
    {P₁ Y₁ : Type} [DecidableEq P₁] [Fintype Y₁] [DecidableEq Y₁]
    {H₁ : ℕ}
    (orb : RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) → Multiplicative S) ≃ P₁ × Y₁)
    (row : (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × (Fin k × β → JetIndex d J × G)) × P₁ ≃ Fin H₁)
    (col : (Fin k → Fin N) × ((((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × ((Fin k × β → JetIndex d J) ×
      (Fin (r-k) → Fin N))) × P₁) ≃ Fin H₁)
    {x B₀ ε δ : ℝ} {bad : ℕ} (hx : 8 ≤ x)
    (hb : bad * ⌊x⌋₊^40 ≤ 2 * Fintype.card G)
    (hn : Fintype.card (Fin k × β) ≤ ⌈x⌉₊^2) (hk : 0 < k)
    (hedge : (2 * ⌈x⌉₊^19) * (k*m₀) ≤ N)
    (hB : 0 ≤ B₀) (hε : 0 ≤ ε)
    (hδ : (Fintype.card (Fin k × β):ℝ) * ε * (B₀+ε)^(Fintype.card (Fin k × β)-1) ≤ δ)
    (hqmul : ∀ r a c, q r (a*c) = q r a + q r c)
    (hχmul : ∀ r a c, χ r (a*c) = χ r a * χ r c) :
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
    let X := (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) × ((RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (Fin k × β → G)) × (Fin k × β → JetIndex d J))
    let n := Fintype.card (Fin k × β)
    let r₂ := Fintype.card (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) * (Fintype.card (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) * (n *
      (bad * (jetIndices d J).card) * Fintype.card (JetIndex d J × G) ^ (n - 1))) +
      Fintype.card (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) * (Fintype.card (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) * (Fintype.card W * (N^(k-1)*(k*m₀))))
    (r₂:ℝ) / Fintype.card X ≤ (x^19)⁻¹ ∧
    (U * V = 1 → ∀ (z : Fin k → ℤ), (∀ a, (z a).natAbs ≤ m₀) →
      let Z := globalShiftIdeal τ J χ q hq (fun a => M a.1) idx (activeShift (activeEmbedding idx (targetGridKey e coord p)) z)
      (∀ a i j, ‖Z a i j‖ ≤ B₀) →
      ∀ T : Fin k × β → Matrix (JetIndex d J × G) (JetIndex d J × G) K,
      (∀ a, ∃ L E' : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
        (T a).map τ = Z a + L + E' ∧ L.rank ≤ bad * (jetIndices d J).card ∧
          ∀ i j, ‖E' i j‖ ≤ ε) →
      ∃ L' E' : Matrix X X ℂ,
        (globalBlocks (fun _ : (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) => globalShiftJointField (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) T)).map τ =
        passiveTransport E₀ E₁ (globalPassiveCore fr row col U) *
        selectionAlphabet N Finset.univ u (spectatorAction (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W) (labelAction (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L)) (Sum.inl z) *
        passiveTransport E₁ E₀ (globalPassiveCore fr row col V.transpose).transpose + L' + E' ∧
        L'.rank ≤ r₂ ∧ ∀ i j, ‖E' i j‖ ≤ δ) := by
  intro W fr rows E₀ E₁ U V u X n r₂
  obtain ⟨budget,run⟩ := target_shift19 (K:=K) (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L)
    (Fin k × β) G W fr hx hb hn hk hedge
  refine ⟨budget,?_⟩
  intro huv z hz Z hZ T hT
  have h := globalShiftUniform_ideal (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) τ J χ q hq (fun a => M a.1)
    idx (activeEmbedding idx (targetGridKey e coord p)) z hqmul hχmul V huv
  have hr := globalShift_main_transport (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L (targetGridLabels e S β) fr orb row col
    U V Finset.univ u z Z h
  obtain ⟨L',E',eq,hL,hE⟩ := run τ z hz T Z B₀ ε hB hε hZ hT _ hr
  exact ⟨L',E',eq,hL,fun i j => (hE i j).trans hδ⟩

end
end Q484.Stopping
#print axioms Q484.Stopping.target_shift_rank


