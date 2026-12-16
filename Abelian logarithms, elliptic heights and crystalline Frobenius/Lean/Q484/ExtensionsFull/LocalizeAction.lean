import Q484.ExtensionsFull.LocalizeActual
import Q484.Smooth.FourierActual
import Q484.Smooth.FourierBoxAction
import Q484.Upper.LetterBlocks
namespace Q484.ExtensionsFull
open Q484.Smooth
open Q484.Upper Q484.Compression Q484.Corners Q484.Arch
open scoped Classical
set_option maxHeartbeats 15000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {α β Ξ G K : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [DecidableEq (α → β)] [Group G] [Fintype G] [DecidableEq G] [Field K] [NumberField K]
    {d N k m J J₀ : ℕ} [NeZero N]
local notation "P₁" => ↥((fullSelectionIndices α (β × Fin d))ᶜ)
local notation "F₁" => collapsedFull P₁ (α → β)
local notation "T₁" => RetainedBox F₁ m J

theorem localized_action (S : AddSubgroup ((α → Fin d) → ZMod N))
    (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (τ : K →+* ℂ) (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (s : Ξ → ℤ) (admissible : Ξ → Prop)
    (Z₀ : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (w : ↥(allSelections α (β × Fin d)) → (P₁ ⊕ (α → β)) → K)
    (χ : α × β → G → G →* Kˣ) (ζ : K) (Q qG : α × β → G → Fin d → ZMod N)
    (hqG : ∀ a, Function.Bijective (qG a))
    (M D : α → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ t, D t * M t = 1)
    (e : Fin k ≃ α × β × Fin d)
    (p : Subtype P₀ ≃ Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N))))
    (r side bad L : ℕ) (hbad : bad * r ^ 8 ≤ Fintype.card G)
    (hr : 4 * r^3 * Fintype.card (α × β) ≤ r^8)
    (hp : 0 < side) (hs : side ≤ N) (hb : 4 * r^3 * (4*k*L) ≤ side)
    {mass bound : ℝ} (hbound : 0 ≤ bound)
    (hm : mass ^ Fintype.card (α × β) ≤ bound)
    {B ε δ : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hδ : (Fintype.card (α × β) : ℝ) * ε * (B + ε)^(Fintype.card (α × β) - 1) ≤ δ)
    (hz : ∀ l, admissible l → ∀ f, letter l = Sum.inl f → ∀ a : α × β,
      ∃ P W : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
        P * simplexSampleU τ (χ a) J₀ (M a.1) (qG a) =
          simplexSampleU τ (χ a) J₀ (M a.1) (qG a) * W ∧
        (∀ x y, W x y ≠ 0 → ∀ i,
          (((qG a x.2 i).val : ℤ) + N * (x.1.val i : ℤ) -
           ((qG a y.2 i).val + N * (y.1.val i : ℤ))).natAbs ≤ L) ∧
        (∀ i j, ‖W i j‖ ≤ mass) ∧
        (∀ i j, ‖(Z₀ (l,a)).map τ i j‖ ≤ B) ∧
        ∃ H E, (Z₀ (l,a)).map τ = P + H + E ∧ H.rank ≤ bad * (jetIndices d J₀).card ∧
          ∀ i j, ‖E i j‖ ≤ ε) :
    BoxAction (m := m) (J := J) (J₀ := J₀) S P₀ τ
      (letterBlocks P₀ F₁ m J J₀ letter s Z₀ w χ ζ Q) letter admissible χ qG hqG M D e p
      r side bound δ := by
  apply fourierBoxAction (m := m) (J := J) (J₀ := J₀) S P₀ τ _ letter admissible χ qG hqG M D e p
    r side bound δ hbound
  intro F U l hl f hf R hUR hRU C D₂ g V A
  choose P W hc using hz l hl f hf
  simp only [letterBlocks_left P₀ F₁ m J J₀ letter s Z₀ w χ ζ Q l f hf]
  exact localized_actual τ J₀ χ qG hqG (fun a => M a.1) e L P W
    (fun a => (hc a).1) (fun a => (hc a).2.1) p T₁ _ _
    (fourierProper_inverse β m J M D hDM).1 (fun a => Z₀ (l,a)) r side bad hbad hr hp hs hb
    (fun a => (hc a).2.2.1) hbound hm hB hε hδ (fun a => (hc a).2.2.2.1)
    (fun a => (hc a).2.2.2.2) R hUR hRU

end Q484.ExtensionsFull

