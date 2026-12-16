import Q484.Corners.BoxInstallLattice
import Q484.Corners.BoxTangentSplit
noncomputable section
namespace Q484.Corners
open Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {α β γ W Ξ X D : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype D] [DecidableEq D]
    {N n₀ k m J d₀ : ℕ} [NeZero N] {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]

local notation "S₁" => (allSelections α (β × γ))
local notation "P₁" => ↥((fullSelectionIndices α (β × γ))ᶜ)
local notation "F₁" => (collapsedFull P₁ (α → β))
local notation "E₁" => (collapsedEquiv P₁ (α → β))
local notation "G₁" => (α × (β × γ))

variable (u : BoxInputs Ξ X D ↥(allSelections α (β × γ)) ((↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N) × W) k m J d₀ N (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) q)
    (A₀ : Matrix (α → γ) (Fin n₀) ℤ) (res : D → (α → γ) → ZMod N) (s : Ξ → ℤ)
    (d : Ξ → W × (Fin k → Fin N) → (α × (β × γ)) → ℤ)

variable (Λ : Set ((α → γ) → ZMod N)) (label : u.Λ ≃ ↥Λ)
local notation "I₁" => (Fin k → Fin N)
local notation "Y₁" => (Subtype (allowedLabels β Λ))
local notation "T₁" => (RetainedBox F₁ m J)
local notation "Ω₁" => (T₁ × Y₁ × W × I₁)

theorem box_lattice_split (D₀ : Matrix (Fin n₀) (α → γ) ℤ) (hv : u.v₀ = fun _ t => ColumnMap N D₀ (label t).val)
    (h : Fin n₀ → ℂ) (l : Ξ) (mask : Finset (Fin k)) (hl : u.letter l = Sum.inr mask)
    (B L E U : ℝ) (hB : 0 ≤ B) (hL : 1 ≤ L) (hE : 0 ≤ E) (hU : 0 ≤ U) :
    let v := installBoxLattice u A₀ res s d
    let b := matchingEquiv β Λ label W
    let e := reorderEquiv T₁ I₁ b
    let H := fun (_ : ↥F₁) => h
    let z := fun p : Y₁ × W × I₁ => latticeSymbol Λ label A₀ D₀ (fun t => (u.e t).1) res h (s l) (d l p.2) p.1
    let K := J + (F₁).card * (m-1)
    let err := (Fintype.card ↥S₁ : ℝ) * (U * E)
    let T := Matrix.blockDiagonal (fun p => retainedMatrix F₁ m J (polyMul
      (phaseCoupling K (fun j => Complex.exp (z p).1 * expWeight j)
        (phaseLinear (z p).2))))
    (∀ i w a, ‖(v.x l mask i w a : ℂ)‖ ≤ U) →
    (∀ w a j, ‖gridLabelB F₁ v.B₀ j (v.Δ w a j) -
      gridLabelB F₁ H j (v.Δ w a j)‖ ≤ E) →
    (∀ p, ‖Complex.exp (z p).1‖ ≤ B) →
    (∀ p i, ‖(z p).2 i‖ ≤ L) →
    ∀ (V : Matrix X Ω₁ ℂ) (A : Matrix Ω₁ X ℂ) (C D' M : Matrix Ω₁ Ω₁ ℂ) (R : ℕ),
    u.C.submatrix id e = V * C → u.R.submatrix e id = D' * A →
    R ^ 18 * (M - C * T * D').rank ≤ Fintype.card Ω₁ →
    ∃ L₀ E₀ : Matrix X X ℂ, V * M * A = v.U₀ l + L₀ + E₀ ∧
      R ^ 18 * L₀.rank ≤ Fintype.card X ∧
      ∀ x y, ‖E₀ x y‖ ≤ (Fintype.card Ω₁ : ℝ)^2 *
        u.a₁ * u.b₁ * (B * K * (max 1 ((Fintype.card (P₁ ⊕ (α → β)) : ℝ) * (L+err)))^K * err) := by
  intro v b e H z K err T hx ht hc hz V A C D' M R hC hD hr
  let z' := fun p : Y₁ × W × I₁ =>
    let y := b (p.1,p.2.1)
    (∑ a, (v.x l mask p.2.2 y.2 a : ℂ) • (fun t => atomPhase F₁ (gridLabelA F₁ v.v₀)
      (gridLabelB F₁ H) (v.Δ y.2 a) (v.proper y.2 a) (v.scalar y.2 a (fun j => (u.e (t j)).1)) t)) y.1
  have he : z' = z := funext (installed_box_lattice u A₀ res s d Λ label D₀ hv h l mask)
  have hc' : ∀ p, ‖Complex.exp (z' p).1‖ ≤ B := he.symm ▸ hc
  have hz' : ∀ p i, ‖(z' p).2 i‖ ≤ L := he.symm ▸ hz
  refine boxTangentSplit v b l mask hl H B L E U hB hL hE hU hx ht hc' hz'
    V A C D' M R hC hD ?_
  change R ^ 18 * (M - C * Matrix.blockDiagonal (fun p =>
    retainedMatrix F₁ m J (polyMul (phaseCoupling K
      (fun j => Complex.exp (z' p).1 * expWeight j) (phaseLinear (z' p).2)))) * D').rank ≤ _
  rw [he]
  exact hr

end Q484.Corners


