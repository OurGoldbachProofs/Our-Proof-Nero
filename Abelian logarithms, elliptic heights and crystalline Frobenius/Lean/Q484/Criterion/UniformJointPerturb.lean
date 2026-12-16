import Q484.Criterion.UniformCosetProjections
import Q484.Corners.JointPerturb
noncomputable section
namespace Q484.Criterion
open Q484.Corners Q484.Readout
open Q484.Compression Q484.Smooth MvPolynomial
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {α β γ I X : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
  [Fintype I] [DecidableEq I] {N : ℕ} [NeZero N]
local notation "S" => (allSelections α (β × γ))
local notation "P₁" => ↥((fullSelectionIndices α (β × γ))ᶜ)
local notation "F" => (collapsedFull P₁ (α → β))
local notation "G" => (α × (β × γ))
local notation "Σ₁" => (P₁ ⊕ (α → β))

variable [Fintype X] [DecidableEq X] {K : Type} [Field K]

theorem uniformCoset_jointPerturb (m J : ℕ) (s : ℤ) (c : I → ZMod N)
    (r : I → G → ℂ) {σ : Type} [Fintype σ] [DecidableEq σ] {w : ℕ}
    (full : Finset σ) (j₀ : ↥full) (rows : Matrix (α → γ) (Fin w) ℤ)
    (B₀ u : ↥full → Fin w → ℂ) (cost : ℝ)
    (A : Matrix X (RetainedBox F m J × I) ℂ) (D : Matrix (RetainedBox F m J × I) X ℂ)
    (a b U H ε : ℝ) (hA : ∀ i j, ‖A i j‖ ≤ a) (hD : ∀ i j, ‖D i j‖ ≤ b)
    (hU : 0 ≤ U) (hH : 1 ≤ H) (hε : 0 ≤ ε)
    (hr : ∀ i (q : ↥S), ‖∏ j ∈ q.val, r i j‖ ≤ U)
    (herr : ∀ j y, ‖gridLabelB full B₀ j y - gridLabelB full u j y‖ ≤
      cost * ∑ i, ‖(y i : ℂ)‖)
    (hh : ∀ g, ‖∑ i, (rows g i : ℂ) * u j₀ i‖ ≤ H)
    (hbudget : ∀ g, ‖∑ i, (rows g i : ℂ) * u j₀ i‖ +
      cost * ∑ i, ‖(rows g i : ℂ)‖ ≤ H)
    (he : ∀ g, cost * ∑ i, ‖(rows g i : ℂ)‖ ≤ ε) (τ : K →+* ℂ) (Z : Matrix X X K)
    (T : Matrix X X ℂ) (r₁ r₀ : ℕ) (e : ℝ) :
    let h := fun g => ∑ i, (rows g i : ℂ) * u j₀ i
    let h' := fun g => ∑ i, (rows g i : ℂ) * B₀ j₀ i
    let E := fun f => expandMatrix (fullSelectionIndices α (β × γ)) (fullDirectionMatrix β f)
    let n := J + (F).card * (m-1)
    let M := fun f => Matrix.blockDiagonal (fun i : I => retainedMatrix F m J (polyMul
      (phaseCoupling n (fun j => ZMod.stdAddChar (c i) ^ s * expWeight j * (s : ℂ)^j)
        (phase S (rowForm (E f)) (r i)))))
    let L := max 1 (‖(s : ℂ)‖ * (Fintype.card ↥S * (U * H)))
    let δ := ‖(s : ℂ)‖ * (Fintype.card ↥S * (U * ε))
    (Z.map τ - A * M h' * D).rank ≤ r₁ →
    (∃ L₀ E₀ : Matrix X X ℂ, A * M h * D = T + L₀ + E₀ ∧ L₀.rank ≤ r₀ ∧
      ∀ i j, ‖E₀ i j‖ ≤ e) →
    ∃ L₁ E₁ : Matrix X X ℂ, Z.map τ = T + L₁ + E₁ ∧ L₁.rank ≤ r₁ + r₀ ∧
      ∀ i j, ‖E₁ i j‖ ≤ e + (Fintype.card (RetainedBox F m J × I) : ℝ)^2 * a * b *
        (1 * n * (max 1 ((Fintype.card Σ₁ : ℝ) * L))^n * δ) := by
  intro h h'
  exact jointPerturb m J s c r h h' A D a b U H ε hA hD hU hH hε hr hh
    (uniformCoset_latticeBound full j₀ rows B₀ u cost H herr hbudget)
    (fun g => (herr j₀ (rows g)).trans (he g)) τ Z T r₁ r₀ e

theorem uniformCoset_zeroError {σ Y Q : Type} [Fintype σ] [DecidableEq σ] {w : ℕ}
    (full : Finset σ) (j₀ : ↥full) (B₀ : ↥full → Fin w → ℂ)
    (hc : ∀ j, B₀ j = B₀ j₀) (Δ : Y → Q → ↥full → Fin w → ℤ) :
    ∀ y j i, ‖gridLabelB full B₀ i (Δ y j i) -
      gridLabelB full (fun _ => B₀ j₀) i (Δ y j i)‖ ≤ 0 := by
  intro y j i
  simp only [gridLabelB, hc i, sub_self, norm_zero, le_refl]

end Q484.Criterion
