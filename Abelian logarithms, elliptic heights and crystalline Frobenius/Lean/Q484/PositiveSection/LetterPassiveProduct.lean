import Q484.Smooth.GlobalPassiveRows
import Q484.Smooth.GlobalPhysicalBlocks
import Q484.Smooth.GlobalPhysical
import Q484.Smooth.GlobalBlocksBounds
import Q484.Smooth.SelectionNorm
namespace Q484.PositiveSection
open Q484.Smooth
open Q484.Compression Q484.Corners Q484.Upper
open scoped NumberField
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
noncomputable section
variable {α β σ K G : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype σ] [DecidableEq σ] [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] {d N : ℕ} [NeZero N]

set_option maxHeartbeats 9400000 in
theorem letterPassiveProduct (τ : K →+* ℂ) (hd : 0 < d) (full : Finset σ) (m L J : ℕ)
    (v : ↥(allSelections α (β × Fin d)) → σ → K)
    (χ : α × β → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (ζ : K) (hζ : ζ ^ N = 1)
    (M D : α × β → Matrix (Fin d) (Fin d) ℂ) (q : α × β → G → Fin d → ZMod N)
    (hDM : ∀ r, D r * M r = 1)
    {B H : ℝ} (hB : 1 ≤ B) (hM : ∀ r i j, ‖M r i j‖ ≤ B)
    (hD : ∀ r i j, ‖D r i j‖ ≤ B) (hH : 0 ≤ H)
    (hr : 1 + d * (B * (N + (N : ℝ) * J)) ≤ Real.exp H)
    (E : Matrix ↥(allSelections α (β × Fin d)) σ ℂ) (hv : ∀ c j, τ (v c j) = E c j)
    (den : ℕ) (hden : ∀ i j, (den : K) * v i j ∈ (integralClosure ℤ K).toSubring)
    {bound : ℝ} (hb : 0 ≤ bound) (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ bound)
    (P : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)] (hJ : 0 < J)
    {Q T₁ W₁ P₁ Y : Type} [Fintype Q] [DecidableEq Q] [Fintype T₁] [DecidableEq T₁]
    [Fintype W₁] [DecidableEq W₁] [DecidableEq P₁] [Fintype Y] [DecidableEq Y]
    {k n H₁ : ℕ} [NeZero n]
    (lab : Subtype P ≃ (↥full → T₁) × Q) (fr : W₁ × (Fin k → Fin n) ≃ (α × β → JetIndex d J × G))
    (orb : RetainedBox full m L × (↥full → T₁) ≃ P₁ × Y)
    (row : (Q × (α × β → JetIndex d J × G)) × P₁ ≃ Fin H₁)
    (idx : (Fin k → Fin n) × ((Q × W₁) × P₁) ≃ Fin H₁)
    (S : Finset (Finset (Fin k))) (u : ↥S → Q × W₁ → (↥full → T₁) → ℂ × (σ → ℂ))
    (s : Finset (Fin k)) :
    let Λ := Subtype P
    let A := RetainedBox full m L
    let T := L + full.card * (m-1)
    let C := multiJointC A (fun r => simplexSampleU τ (χ r) J (M r) (q r))
    let R := multiJointD A (fun r => simplexSampleD τ (χ r) J (D r) (q r))
    let Z := fun l : Λ => globalJet full m L J v χ ζ q l.val
    let W := fun p : Λ × (α × β → JetIndex d J × G) =>
      globalJetIdeal τ full m L J E ζ M q p.1.val p.2
    let rows := multiJointRows A (α × β) G d J
    let e := ((Equiv.refl Λ).prodCongr rows).trans (globalPassiveRow lab orb row)
    let f := passiveEquiv (spectatorEquiv orb (Q × W₁)) idx
    let U := jointMatrix (fun r => simplexSampleU τ (χ r) J (M r) (q r))
    let V := jointMatrix (fun r => simplexSampleD τ (χ r) J (D r) (q r))
    (∀ i, W i = phaseAction full m L (couplingPhase S u s (globalPassiveLabels lab fr i))) →
    ∀ b : ℝ, 0 ≤ b → (∀ y i j, ‖W y i j‖ ≤ b) →
    ∀ i j, ‖(passiveTransport e f (globalPassiveCore fr row idx U) *
      selectionAlphabet n S u (spectatorAction (Q × W₁) (labelAction full m L)) (Sum.inr s) *
      passiveTransport f e (globalPassiveCore fr row idx V.transpose).transpose) i j‖ ≤
      (Fintype.card (A × (Λ × (α × β → JetIndex d J × G))) : ℝ) *
       ((Fintype.card (A × (Λ × (α × β → JetIndex d J × G))) *
       (Real.exp (J * H)^Fintype.card (α × β) * b)) * simplexLoss d J B^Fintype.card (α × β)) := by
  intro Λ A T C R Z W rows e f U V hw
  have h := globalPhysicalBlocks τ hd full m L J v χ hχ ζ hζ M D q hDM hB hM hD hH hr E hv den hden hb hall P hJ
  have he := globalPassiveAction_rows full m L lab fr orb row idx rows U V S u s W hw
  change globalBlocksC Λ C * Matrix.blockDiagonal W * globalBlocksD Λ R =
    passiveTransport e f (globalPassiveCore fr row idx U) *
      selectionAlphabet n S u (spectatorAction (Q × W₁) (labelAction full m L)) (Sum.inr s) *
      passiveTransport f e (globalPassiveCore fr row idx V.transpose).transpose at he
  rw [← he]
  intro b hb' hw' i j
  exact productEntry_norm_le (productEntry_norm_le h.2.2.2.2.1
    (diagonalEntryBound hb' W hw')) h.2.2.2.2.2.1 i j

end
end Q484.PositiveSection


