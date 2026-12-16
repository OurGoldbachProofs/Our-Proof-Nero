import Q484.Smooth.GlobalShiftActual
import Q484.Smooth.GlobalProperBlocks
import Q484.Corners.LabelEquiv

namespace Q484.Upper
open Q484.Smooth Q484.Corners Q484.Compression
open scoped Classical
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {α β G K : Type} [Group G] [Fintype G] [DecidableEq G] [Field K]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [DecidableEq (α → β)]
    {d N k : ℕ} [NeZero N]
    (S : AddSubgroup ((α → Fin d) → ZMod N)) (m J : ℕ)
local notation "P₁" => ↥((fullSelectionIndices α (β × Fin d))ᶜ)
local notation "F₁" => (collapsedFull P₁ (α → β))
local notation "Y₁" => (Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N))))
local notation "T₁" => (RetainedBox F₁ m J)

theorem subboxShift (τ : K →+* ℂ) (J₀ : ℕ)
    (χ : α × β → G → G →* Kˣ) (qG : α × β → G → Fin d → ZMod N)
    (hqG : ∀ r, Function.Bijective (qG r)) (M₀ D' : α → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ t, D' t * M₀ t = 1) (hd : 0 < (F₁ᶜ).card)
    (e : Fin k ≃ α × β × Fin d) (b : Fin k → ℤ)
    {Λ₀ : Type} [Fintype Λ₀] [DecidableEq Λ₀] (p : Λ₀ ≃ Y₁)
    (hqmul : ∀ r a c, qG r (a * c) = qG r a + qG r c)
    (hχ : ∀ r a c, χ r (a * c) = χ r a * χ r c)
    (Z : α × β → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (r side bad : ℕ) (hbad : bad * r ^ 8 ≤ Fintype.card G)
    (hr : 4 * r^3 * Fintype.card (α × β) ≤ r^8)
    (hs : side ≤ N) (hb : 2 * r^3 * (5 * ∑ i, (b i).natAbs) ≤ side)
    {B ε δ : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hδ : (Fintype.card (α × β) : ℝ) * ε * (B + ε)^(Fintype.card (α × β) - 1) ≤ δ) :
    let P := globalShiftIdeal τ J₀ χ qG hqG (fun t => M₀ t.1) e b
    let X := Λ₀ × ((T₁ × (α × β → G)) × (α × β → JetIndex d J₀))
    let f := p.prodCongr (Equiv.refl ((T₁ × (α × β → G)) × (α × β → JetIndex d J₀)))
    let U := (globalBlocksC Y₁ (multiJointC T₁
      (fun a => simplexSampleU τ (χ a) J₀ (M₀ a.1) (qG a)))).submatrix f id
    (∀ a i j, ‖P a i j‖ ≤ B) →
    (∀ a, ∃ L E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (Z a).map τ = P a + L + E ∧ L.rank ≤ bad * (jetIndices d J₀).card ∧ ∀ i j, ‖E i j‖ ≤ ε) →
    ∀ V₀ : Matrix (T₁ × Y₁ × (α × β → JetIndex d J₀ × G)) X ℂ, U * V₀ = 1 → V₀ * U = 1 →
    let I₂ := α × β → JetIndex d J₀ × G
    let C := Matrix.blockDiagonal (fun _ : Y₁ × I₂ =>
      retainedMatrix F₁ m J (subEnd (globalProper (α → β) (fun t : α × β => M₀ t.1))))
    let D₂ := Matrix.blockDiagonal (fun _ : Y₁ × I₂ =>
      retainedMatrix F₁ m J (subEnd (globalProper (α → β) (fun t : α × β => D' t.1))))
    let g := (Equiv.refl T₁).prodCongr ((Equiv.refl Y₁).prodCongr (jetBoxEquiv qG hqG e J₀))
    let V := (U * C).submatrix id g
    let A := (D₂ * V₀).submatrix g id
    ∃ o : (α × β → JetIndex d J₀) → Fin k → ℤ, Function.Injective (boxPosition (N := N) o) ∧
      2 * r^3 * (5 * ∑ i, (b i).natAbs) ≤ side ∧
      ∃ L E : Matrix X X ℂ,
        (globalBlocks (fun _ : Λ₀ => globalShiftJointField T₁ Z)).map τ -
          V * registerShift T₁ (registerShift Y₁ (globalMatrix N o (-b) 1)) * A = L + E ∧
        2 * r^3 * L.rank ≤ Fintype.card X ∧ ∀ i j, ‖E i j‖ ≤ δ := by
  intro P X f U hP hZ V₀ hUV hVU
  have hCD := (globalProper_rank M₀ D' hDM 0 (0 : α × β → Fin d → ℂ) 0 0 m J hd).1
  exact globalShift_actual τ J₀ χ qG hqG (fun t => M₀ t.1) e b p T₁ hqmul hχ
    (retainedMatrix F₁ m J (subEnd (globalProper (α → β) (fun t : α × β => M₀ t.1))))
    (retainedMatrix F₁ m J (subEnd (globalProper (α → β) (fun t : α × β => D' t.1))))
    hCD Z r side bad hbad hr hs hb hB hε hδ hP hZ V₀ hUV hVU

end Q484.Upper
