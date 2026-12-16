import Q484.Smooth.GlobalCouplingUniform
import Q484.Smooth.GlobalPhysicalPassive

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





theorem target_phase_rank (τ : K →+* ℂ) (hd : 0 < d) (m₀ L J : ℕ)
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
    (s : Finset (Fin k))
    (hdv : ∀ i j, v i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ 1)
    (hz : ζ ^ N = 1) :
    let a := -((-1 : ℤ)^(k-s.card))
    let W := (Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N)
    let fr := globalRegister q hq idx (uniformPick (activeEmbedding idx (targetGridKey e coord p))) J
    let Z := fun y : (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) => globalJet (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L J (fun i j => (a:K) * v i j) χ (ζ ^ a) q y.val
    let rows := multiJointRows (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) (Fin k × β) G d J
    let E₀ := ((Equiv.refl (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))))).prodCongr rows).trans (globalPassiveRow (targetGridLabels e S β) orb row)
    let E₁ := passiveEquiv (spectatorEquiv orb (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)) col
    let U := jointMatrix (fun a => simplexSampleU τ (χ a) J (M a.1) (q a))
    let V := jointMatrix (fun a => simplexSampleD τ (χ a) J (D a.1) (q a))
    let u := coordinatePhase (gridCoefficient (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) (targetGridEmbedding e coord)
        (globalLabelValue S coord) (globalDirectionValue M h e coord) (globalBothRest M h S))
        (uniformGridOffset e coord idx p J) (targetGridEmbedding e coord p)
    J * ((globalBlocks Z).map τ - passiveTransport E₀ E₁ (globalPassiveCore fr row col U) *
      selectionAlphabet N Finset.univ u (spectatorAction (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W) (labelAction (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L)) (Sum.inr s) *
      passiveTransport E₁ E₀ (globalPassiveCore fr row col V.transpose).transpose).rank ≤
      Fintype.card (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) * (Fintype.card (Fin k × β) * d * (L + ((collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β))).card * (m₀-1)) * Fintype.card
        ((RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (Fin k × β → G)) × (Fin k × β → JetIndex d J))) := by
  intro a W fr Z rows E₀ E₁ U V u
  have hroot : (ζ ^ a) ^ N = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz, one_zpow]
  have hnorm : ‖(a:ℂ)‖ = 1 := by simp [a]
  refine globalPhysicalPassive τ hd (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L J (fun i j => (a:K) * v i j) χ hχ
    (ζ ^ a) hroot (fun a => M a.1) (fun a => D a.1) q (fun a => hDM a.1) hB
    (fun a => hM a.1) (fun a => hD a.1) hH hr ((a:ℂ) • (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h))) ?_ 1 ?_
    (bound := 1) zero_le_one ?_ _ hJ (targetGridLabels e S β) fr orb row col Finset.univ u s ?_
  · intro c j
    simp [hv, Matrix.smul_apply]
  · intro i j
    simp only [Nat.cast_one, one_mul]
    simpa only [zsmul_eq_mul] using (integralClosure ℤ K).toSubring.zsmul_mem (hdv i j) a
  · intro ψ i j
    rw [map_mul,map_intCast,norm_mul,hnorm,one_mul]
    exact hall ψ i j
  · exact globalCoupling_uniform M h e S coord idx p τ m₀ L J v hv ζ hζ q hq s

end
end Q484.Stopping


#print axioms Q484.Stopping.target_phase_rank


