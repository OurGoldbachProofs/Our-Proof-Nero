import Q484.ExtensionsFull.LocalizeAction
import Q484.Upper.BoxWideFiber
noncomputable section
namespace Q484.ExtensionsFull
open Q484.Upper
variable {Pwide : ℝ}
open Q484.Corners
open Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {α β Ξ ι : Type} {d J₀ : ℕ} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [DecidableEq (α → β)]
    [Fintype ι]
    {N k m J : ℕ} [NeZero N]

local notation "W₀" => (α × β → JetIndex d J₀)
local notation "S₁" => (allSelections α (β × (Fin d)))
local notation "P₁" => ↥((fullSelectionIndices α (β × (Fin d)))ᶜ)
local notation "F₁" => (collapsedFull P₁ (α → β))

local notation "G₁" => (α × (β × (Fin d)))

open Q484.Stopping
variable (r₀ : (α → Fin d) ≃ ι) (Sg : AddSubgroup (ι → ZMod N))
    (s : Ξ → ℤ)
local notation "S" => (Sg.map (targetEquiv N r₀).toAddMonoidHom)
local notation "Λ" => (S : Set ((α → (Fin d)) → ZMod N))
local notation "I₁" => (Fin k → Fin N)
local notation "Y₁" => (Subtype (allowedLabels β Λ))
local notation "T₁" => (RetainedBox F₁ m J)
local notation "Ω₁" => (T₁ × Y₁ × W₀ × I₁)

open Q484.Tensor Q484.Scales

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
local notation "I₂" => (α × β → JetIndex d J₀ × G)
local notation "Ω₂" => (T₁ × Y₁ × I₂)

variable (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop) [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
local notation "X₀" => (Subtype P₀ × ((T₁ × (α × β → G)) × W₀))

variable {K₀ : Type} [Field K₀] [NumberField K₀] (τ : K₀ →+* ℂ) (Z₀ : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K₀)
    (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k)) (admissible : Ξ → Prop)
    (M₀ : α → Matrix (Fin d) (Fin d) ℂ) (h : (α → Fin d) → ℂ)
    (e : Fin k ≃ α × β × Fin d) (B R : ℕ) (tol : ℝ)

include e in
theorem localized_fiber
    (qG : α × β → G → Fin d → ZMod N) (hqG : ∀ r, Function.Bijective (qG r))
    (χ : α × β → G → G →* K₀ˣ) (hχ : ∀ r, Function.Injective (χ r))
    (p : Subtype P₀ ≃ Y₁) (κ : (ZMod N)ˣ) (g : Matrix (Fin d) (Fin d) (ZMod N))
    (hp : ∀ l, (p l).val = globalRelabel κ g l.val)
    (ζ : K₀) (hζ : τ ζ = ZMod.stdAddChar κ.val)
    (Q : α × β → G → Fin d → ZMod N)
    (hQ : ∀ r a j, ∑ i, qG r a i * g i j = (κ : ZMod N) * Q r a j)
    (hqmul : ∀ r a c, qG r (a * c) = qG r a + qG r c)
    (hχmul : ∀ r a c, χ r (a * c) = χ r a * χ r c)
    (w : ↥S₁ → P₁ ⊕ (α → β) → K₀)
    (hwτ : ∀ c j, τ (w c j) = expandMatrix (fullSelectionIndices α (β × Fin d))
      (fullDirectionMatrix β h) c j)
    (den : ℕ) (hden : ∀ i j, (den : K₀) * w i j ∈ (integralClosure ℤ K₀).toSubring)
    {bound : ℝ} (hbound : 0 ≤ bound) (hall : ∀ ψ : K₀ →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ bound)
    (bad L : ℕ) (hbad : bad * R ^ 8 ≤ Fintype.card G)
    (hr : 4 * R^3 * Fintype.card (α × β) ≤ R^8)
    (hside : 0 < B) (hs : B ≤ N) (hb : 4 * R^3 * (4*k*L) ≤ B)
    {mass Wmax : ℝ} (hWmax : 0 ≤ Wmax)
    (hm : mass ^ Fintype.card (α × β) ≤ Wmax)
    {Zbound ε : ℝ} (hZbound : 0 ≤ Zbound) (hε : 0 ≤ ε)
    (hδ : (Fintype.card (α × β) : ℝ) * ε * (Zbound + ε)^(Fintype.card (α × β) - 1) ≤ tol)
    (hz : ∀ l, admissible l → ∀ f, letter l = Sum.inl f → ∀ a : α × β,
      ∃ P W : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
        P * simplexSampleU τ (χ a) J₀ (M₀ a.1) (qG a) =
          simplexSampleU τ (χ a) J₀ (M₀ a.1) (qG a) * W ∧
        (∀ x y, W x y ≠ 0 → ∀ i,
          (((qG a x.2 i).val : ℤ) + N * (x.1.val i : ℤ) -
           ((qG a y.2 i).val + N * (y.1.val i : ℤ))).natAbs ≤ L) ∧
        (∀ i j, ‖W i j‖ ≤ mass) ∧
        (∀ i j, ‖(Z₀ (l,a)).map τ i j‖ ≤ Zbound) ∧
        ∃ H E, (Z₀ (l,a)).map τ = P + H + E ∧ H.rank ≤ bad * (jetIndices d J₀).card ∧
          ∀ i j, ‖E i j‖ ≤ ε)
    (hright : ∀ l, admissible l → ∀ mask, letter l = Sum.inr mask → s l = 1 ∨ s l = -1) :
    BoxWideFiber (Pwide := Pwide) (k := k) (m := m) (J := J) (J₀ := J₀)
      (G := G) r₀ Sg s P₀ τ (letterBlocks P₀ F₁ m J J₀ letter s Z₀ w χ ζ Q)
      admissible M₀ h B R tol Wmax := by
  refine boxWideFiber_of_letters (J₀ := J₀) (m := m) (J := J) (G := G) (k := k)
    r₀ Sg s P₀ τ _ letter admissible M₀ h e B R tol qG hqG χ hχ p κ g hp ζ hζ Q hQ hqmul hχmul
    w hwτ den hden hbound hall Wmax ?_ ?_
  · intro D hDM
    exact localized_action S P₀ τ letter s admissible Z₀ w χ ζ Q qG hqG M₀ D hDM e p
      R B bad L hbad hr hside hs hb hWmax hm hZbound hε hδ hz
  · exact fun l hl mask heq => ⟨hright l hl mask heq,
      letterBlocks_right P₀ F₁ m J J₀ letter s Z₀ w χ ζ Q l mask heq⟩
end Q484.ExtensionsFull



