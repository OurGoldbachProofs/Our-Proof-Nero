import Q484.Upper.SubboxOrigin
import Q484.Upper.SubboxShift
noncomputable section
namespace Q484.Upper
open Q484.Corners
open Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {α β Ξ D : Type} {d J₀ : ℕ} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [DecidableEq (α → β)]
    [Fintype D] [DecidableEq D]
    {N n₀ k m J d₀ : ℕ} [NeZero N] {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]

local notation "W₀" => (α × β → JetIndex d J₀)
local notation "S₁" => (allSelections α (β × (Fin d)))
local notation "P₁" => ↥((fullSelectionIndices α (β × (Fin d)))ᶜ)
local notation "F₁" => (collapsedFull P₁ (α → β))

local notation "G₁" => (α × (β × (Fin d)))

variable (S : AddSubgroup ((α → (Fin d)) → ZMod N))
    (A₀ : Matrix (α → (Fin d)) (Fin n₀) ℤ) (s : Ξ → ℤ)
local notation "Λ" => (S : Set ((α → (Fin d)) → ZMod N))
local notation "I₁" => (Fin k → Fin N)
local notation "Y₁" => (Subtype (allowedLabels β Λ))
local notation "T₁" => (RetainedBox F₁ m J)
local notation "Ω₁" => (T₁ × Y₁ × W₀ × I₁)

open Q484.Tensor

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
local notation "I₂" => (α × β → JetIndex d J₀ × G)
local notation "Ω₂" => (T₁ × Y₁ × I₂)

variable (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop) [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
local notation "X₀" => (Subtype P₀ × ((T₁ × (α × β → G)) × W₀))

def BoxAction {K : Type} [Field K] (τ : K →+* ℂ) (Z : Ξ → Matrix X₀ X₀ K)
    (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k)) (admissible : Ξ → Prop)
    (χ : α × β → G → G →* Kˣ) (qG : α × β → G → Fin d → ZMod N)
    (hqG : ∀ r, Function.Bijective (qG r))
    (M₀ D' : α → Matrix (Fin d) (Fin d) ℂ)
    (e : Fin k ≃ α × β × Fin d) (p : Subtype P₀ ≃ Y₁)
    (R B : ℕ) (bound tol : ℝ) : Prop :=
    let f := p.prodCongr (Equiv.refl ((T₁ × (α × β → G)) × W₀))
    let U := (globalBlocksC Y₁ (multiJointC T₁
      (fun a => simplexSampleU τ (χ a) J₀ (M₀ a.1) (qG a)))).submatrix f id
    ∀ V₀ : Matrix Ω₂ X₀ ℂ, U * V₀ = 1 → V₀ * U = 1 →
    let C := Matrix.blockDiagonal (fun _ : Y₁ × I₂ =>
      retainedMatrix F₁ m J (subEnd (globalProper (α → β) (fun t : α × β => M₀ t.1))))
    let D₂ := Matrix.blockDiagonal (fun _ : Y₁ × I₂ =>
      retainedMatrix F₁ m J (subEnd (globalProper (α → β) (fun t : α × β => D' t.1))))
    let g := (Equiv.refl T₁).prodCongr ((Equiv.refl Y₁).prodCongr (jetBoxEquiv qG hqG e J₀))
    let V := (U * C).submatrix id g
    let A := (D₂ * V₀).submatrix g id
    ∃ mat : Ξ → Matrix (W₀ × I₁) (W₀ × I₁) ℂ,
    (∀ l i j, mat l i j ≠ 0 → subboxOrigin e B i = subboxOrigin e B j) ∧
    (∀ l i j, ‖mat l i j‖ ≤ bound) ∧
    ∀ l, admissible l → ∀ f, letter l = Sum.inl f →
      ∃ L E₀ : Matrix X₀ X₀ ℂ, (Z l).map τ - V * registerShift T₁
        (registerShift Y₁ (mat l)) * A = L + E₀ ∧
        2 * R^3 * L.rank ≤ Fintype.card X₀ ∧ ∀ i j, ‖E₀ i j‖ ≤ tol
end Q484.Upper

