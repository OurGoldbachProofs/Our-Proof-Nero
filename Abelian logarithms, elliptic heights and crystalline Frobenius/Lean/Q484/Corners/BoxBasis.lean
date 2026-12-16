import Q484.Corners.SubboxLattice
import Q484.Corners.BoxLatticeSplit
import Q484.Corners.BoxInstall
import Q484.Corners.BoxReorder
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

theorem box_basis
    (D₀ : Matrix (Fin n₀) (α → γ) ℤ) (hv : u.v₀ = fun _ t => ColumnMap N D₀ (label t).val)
    (hres : ∀ t, (label t).val - ColumnMap N A₀ (ColumnMap N D₀ (label t).val) = res (u.e t).1)
    (origin : W × I₁ → G₁ → ℤ) (mat : Ξ → Matrix (W × I₁) (W × I₁) ℂ)
    (hsupp : ∀ l i j, mat l i j ≠ 0 → origin i = origin j) (h : Fin n₀ → ℂ)
    (R : ℕ) (hJ : 0 < J) (hd : 0 < (F₁ᶜ).card)
    (budget : R ^ 18 * ((F₁ᶜ).card * (Fintype.card β ^ Fintype.card α * m)) ≤ J)
    {U H : ℝ} (hU : 1 ≤ U) (hρ : ∀ i x, ‖(origin i x : ℂ)‖ ≤ U)
    (hh : ∀ g, ‖∑ i, (A₀ g i : ℂ) * h i‖ ≤ H)
    (V : Matrix X Ω₁ ℂ) (A : Matrix Ω₁ X ℂ) (hAV : A * V = 1) (hVA : V * A = 1)
    {v a : ℝ} (hV : ∀ i j, ‖V i j‖ ≤ v) (hA : ∀ i j, ‖A i j‖ ≤ a) :
    let b := matchingEquiv β Λ label W
    let E := expandMatrix (fullSelectionIndices α (β × γ))
      (fullDirectionMatrix β (fun g => ∑ i, (A₀ g i : ℂ) * h i))
    let ρ := fun (p : W × I₁) j => (origin p j : ℂ)
    let r := fun (p : W × I₁) j => (origin p j : ZMod N)
    let K := J + (F₁).card * (m-1)
    let bound := cornerEntryBound α β γ m J U H
    ∃ (C D' : Matrix Ω₁ Ω₁ ℂ) (cd : C * D' = 1) (dc : D' * C = 1)
      (cl : ∀ i j, ‖C i j‖ ≤ bound) (dl : ∀ i j, ‖D' i j‖ ≤ bound),
    let t := installBoxBasis u b V A C D' hAV hVA dc cd hV hA cl dl
    let w := installBoxLattice t A₀ res s d
    (∀ (l : Ξ), u.letter l = Sum.inl (boxRegister (P₁ → ZMod N) (mat l)) →
      w.U₀ l = V * registerShift T₁ (registerShift Y₁ (mat l)) * A) ∧
    ∀ (l : Ξ) (mask : Finset (Fin k)), u.letter l = Sum.inr mask →
    let Δ := fun i j => (d l i j : ℂ)
    let δ := fun i j => (d l i j : ZMod N)
    let χ := fun (_ : W × I₁) (x : ZMod N) (j : ℕ) =>
      ZMod.stdAddChar x ^ (s l) * expWeight j * (s l : ℂ)^j
    let M := Matrix.blockDiagonal (fun i : Y₁ × W × I₁ => retainedMatrix F₁ m J (polyMul
      (phaseCoupling K (scalarWeights S₁ (allowedLabels β Λ) χ (r + δ) i)
        (phase S₁ (rowForm E) ((ρ + Δ) i.2)))))
    let z := fun p : Y₁ × W × I₁ => latticeSymbol Λ label A₀ D₀ (fun j => (u.e j).1) res h (s l) (d l p.2) p.1
    ∀ (B L ε Z : ℝ), 0 ≤ B → 1 ≤ L → 0 ≤ ε → 0 ≤ Z →
    let err := (Fintype.card ↥S₁ : ℝ) * (Z * ε)
    (∀ i y j, ‖(w.x l mask i y j : ℂ)‖ ≤ Z) →
    (∀ y j i, ‖gridLabelB F₁ w.B₀ i (w.Δ y j i) -
      gridLabelB F₁ (fun _ => h) i (w.Δ y j i)‖ ≤ ε) →
    (∀ p, ‖Complex.exp (z p).1‖ ≤ B) →
    (∀ p i, ‖(z p).2 i‖ ≤ L) →
    ∃ L₀ E₀ : Matrix X X ℂ, V * M * A = w.U₀ l + L₀ + E₀ ∧
      R ^ 18 * L₀.rank ≤ Fintype.card X ∧
      ∀ x y, ‖E₀ x y‖ ≤ (Fintype.card Ω₁ : ℝ)^2 *
        w.a₁ * w.b₁ * (B * K * (max 1 ((Fintype.card (P₁ ⊕ (α → β)) : ℝ) * (L+err)))^K * err) := by
  intro b E ρ r K bound
  obtain ⟨C,D',cd,dc,cl,dl,hs,hr⟩ := subbox_lattice (I := I₁)
    Λ label A₀ D₀ (fun j => (u.e j).1) res hres origin h m J R hJ hd budget hU hρ hh
  refine ⟨C,D',cd,dc,cl,dl,?_⟩
  intro t w
  have hC := installBoxBasis_C u b V A C D' hAV hVA dc cd hV hA cl dl
  have hD := installBoxBasis_R u b V A C D' hAV hVA dc cd hV hA cl dl
  constructor
  · intro l hl
    let Q := registerShift T₁ (registerShift Y₁ (mat l))
    have hcq : C * Q * D' = Q := by
      have ht : C * (D' * Q * C) * D' = Q := by
        rw [← Matrix.mul_assoc C, ← Matrix.mul_assoc C D', cd, Matrix.one_mul,
          Matrix.mul_assoc, cd, Matrix.mul_one]
      rw [hs (mat l) (hsupp l)] at ht
      exact ht
    letI := w.finΛ
    letI := w.decΛ
    let label₀ : w.Λ ≃ ↥Λ := label
    let e := reorderEquiv T₁ I₁ (matchingEquiv β Λ label₀ W)
    have hwC : w.C.submatrix id e = V * C := hC
    have hwD : w.R.submatrix e id = D' * A := hD
    have hw := w.U₀_eq l
    dsimp only at hw
    have hl' : w.letter l = Sum.inl (boxRegister (P₁ → ZMod N) (mat l)) := hl
    rw [hl', ← reorder_mul e, boxReorder T₁ β Λ label₀ (mat l), hwC, hwD] at hw
    rw [hw]
    change V * C * Q * (D' * A) = _
    rw [← Matrix.mul_assoc, Matrix.mul_assoc V C, Matrix.mul_assoc V, hcq]
  · intro l mask hl Δ δ χ M z B L ε Z hB hL hε hZ err hx ht hc hz
    exact box_lattice_split t A₀ res s d Λ label D₀ hv h l mask hl B L ε Z hB hL hε hZ
      hx ht hc hz V A C D' M R hC hD (hr (s l) (d l))

end Q484.Corners
