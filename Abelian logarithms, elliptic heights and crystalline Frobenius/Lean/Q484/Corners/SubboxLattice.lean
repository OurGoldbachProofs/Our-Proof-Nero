import Q484.Corners.LatticeSign
import Q484.Corners.Bounded
noncomputable section
namespace Q484.Corners
open Q484.Compression Q484.Smooth Q484.Readout Q484.Criterion
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {α β γ L D₀ : Type} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
  {N w : ℕ} [NeZero N] (Λ : Set ((α → γ) → ZMod N)) (label : L ≃ ↥Λ)
  (A : Matrix (α → γ) (Fin w) ℤ) (D : Matrix (Fin w) (α → γ) ℤ)
  (cosetLabel : L → D₀) (res : D₀ → (α → γ) → ZMod N)

variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
local notation "S" => (allSelections α (β × γ))
local notation "P" => ↥((fullSelectionIndices α (β × γ))ᶜ)
local notation "F" => (collapsedFull P (α → β))
local notation "Y" => (Subtype (allowedLabels β Λ))
local notation "G" => (α × (β × γ))

theorem subbox_lattice
    (hres : ∀ t, (label t).val - ColumnMap N A (ColumnMap N D (label t).val) = res (cosetLabel t))
    (origin : W × I → G → ℤ) (V : Fin w → ℂ)
    (m J R : ℕ) (hJ : 0 < J) (hd : 0 < (Fᶜ).card)
    (budget : R ^ 18 * ((Fᶜ).card * (Fintype.card β ^ Fintype.card α * m)) ≤ J)
    {U H : ℝ} (hU : 1 ≤ U) (hρ : ∀ i x, ‖(origin i x : ℂ)‖ ≤ U)
    (hh : ∀ g, ‖∑ i, (A g i : ℂ) * V i‖ ≤ H) :
    let h := fun g => ∑ i, (A g i : ℂ) * V i
    let T := RetainedBox F m J
    let X := T × Y × W × I
    let E := expandMatrix (fullSelectionIndices α (β × γ)) (fullDirectionMatrix β h)
    let ρ := fun (i : W × I) j => (origin i j : ℂ)
    let r := fun (i : W × I) j => (origin i j : ZMod N)
    let n := J + (F).card * (m-1)
    ∃ C D₁ : Matrix X X ℂ, C * D₁ = 1 ∧ D₁ * C = 1 ∧
    (∀ x y, ‖C x y‖ ≤ cornerEntryBound α β γ m J U H) ∧
    (∀ x y, ‖D₁ x y‖ ≤ cornerEntryBound α β γ m J U H) ∧
    (∀ Z : Matrix (W × I) (W × I) ℂ, (∀ i j, Z i j ≠ 0 → origin i = origin j) →
      D₁ * registerShift T (registerShift Y Z) * C = registerShift T (registerShift Y Z)) ∧
    ∀ (s : ℤ) (d : W × I → G → ℤ),
    let Δ := fun i j => (d i j : ℂ)
    let δ := fun i j => (d i j : ZMod N)
    let χ := fun (_ : W × I) (x : ZMod N) (j : ℕ) =>
      ZMod.stdAddChar x ^ s * expWeight j * (s : ℂ)^j
    let M := Matrix.blockDiagonal (fun i : Y × W × I => retainedMatrix F m J (polyMul
      (phaseCoupling n (scalarWeights S (allowedLabels β Λ) χ (r + δ) i)
        (phase S (rowForm E) ((ρ + Δ) i.2)))))
    let z := fun i : Y × W × I => latticeSymbol Λ label A D cosetLabel res V s (d i.2) i.1
    let B := Matrix.blockDiagonal (fun i => retainedMatrix F m J (polyMul
      (phaseCoupling n (fun j => Complex.exp (z i).1 * expWeight j) (phaseLinear (z i).2))))
    R ^ 18 * (M - C * B * D₁).rank ≤ Fintype.card X := by
  intro h T X E ρ r n
  obtain ⟨C,D₁,cd,dc,hL,hD,hs,hr⟩ := physical_phase_bound (allowedLabels β Λ)
    (allowedLabels_maximal β Λ) r ρ h m J R hJ hd budget hU hρ hh
  refine ⟨C,D₁,cd,dc,hL,hD,?_,?_⟩
  · intro Z hz
    apply hs
    intro i j hij
    constructor <;> funext x <;> simp only [ρ, r, hz i j hij]
  · intro s d Δ δ χ M z B
    have hb : B = Matrix.blockDiagonal (fun i : Y × W × I => retainedMatrix F m J (polyMul
        (phaseCoupling n (scalarWeights S (allowedLabels β Λ) χ δ i)
          (phase S (rowForm E) (Δ i.2))))) := by
      apply congrArg Matrix.blockDiagonal
      funext i
      apply congrArg (fun p => retainedMatrix F m J (polyMul p))
      exact latticeSymbol_eq Λ label A D cosetLabel res hres V s (d i.2) i.1 n
    rw [hb]
    exact hr Δ δ n χ
end Q484.Corners

