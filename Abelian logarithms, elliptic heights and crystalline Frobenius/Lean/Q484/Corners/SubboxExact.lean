import Q484.Corners.SubboxBasis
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

variable (u : CosetInputs Ξ X D ↥(allSelections α (β × γ)) ((↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N) × W) k m J d₀ N (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) q)
    (A₀ : Matrix (α → γ) (Fin n₀) ℤ) (res : D → (α → γ) → ZMod N) (s : Ξ → ℤ)
    (d : Ξ → W × (Fin k → Fin N) → (α × (β × γ)) → ℤ)

variable (Λ : Set ((α → γ) → ZMod N)) (label : u.Λ ≃ ↥Λ)
local notation "I₁" => (Fin k → Fin N)
local notation "Y₁" => (Subtype (allowedLabels β Λ))
local notation "T₁" => (RetainedBox F₁ m J)
local notation "Ω₁" => (T₁ × Y₁ × W × I₁)

private theorem uniformBound {I : Type} [Fintype I] (f : I → ℂ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ i, ‖f i‖ ≤ L := by
  refine ⟨max 1 (∑ i, ‖f i‖), le_max_left _ _, ?_⟩
  intro i
  exact (Finset.single_le_sum (f := fun j => ‖f j‖)
    (fun j _ => norm_nonneg _) (Finset.mem_univ i)).trans (le_max_right _ _)
theorem subbox_exact
    (D₀ : Matrix (Fin n₀) (α → γ) ℤ) (hv : u.v₀ = fun _ t => ColumnMap N D₀ (label t).val)
    (hres : ∀ t, (label t).val - ColumnMap N A₀ (ColumnMap N D₀ (label t).val) = res (u.e t).1)
    (origin : W × I₁ → G₁ → ℤ) (side : ℕ) (hside : 0 < side) (hsN : side ≤ N)
    (ho : ∀ i j : W × I₁, i.1 = j.1 →
      (∀ r, (i.2 r).val / side = (j.2 r).val / side) → origin i = origin j) (h : Fin n₀ → ℂ)
    (hu : ∀ j, u.B₀ j = h) (R : ℕ) (hJ : 0 < J) (hd : 0 < (F₁ᶜ).card)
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
    let t := installCosetBasis u b V A C D' hAV hVA dc cd hV hA cl dl
    let w := installLattice t A₀ res s d
    (∀ (l : Ξ) (f : Fin k → ℤ), u.letter l = Sum.inl f →
      ∀ o : W → Fin k → ℤ, Function.Injective (boxPosition (N := N) o) →
      (V * registerShift T₁ (registerShift Y₁ (globalMatrix N o (-f) 1)) * A -
        w.U₀ l).rank * side ≤ Fintype.card X * (5 * ∑ i, (f i).natAbs)) ∧
    ∀ (l : Ξ) (mask : Finset (Fin k)), u.letter l = Sum.inr mask →
    let Δ := fun i j => (d l i j : ℂ)
    let δ := fun i j => (d l i j : ZMod N)
    let χ := fun (_ : W × I₁) (x : ZMod N) (j : ℕ) =>
      ZMod.stdAddChar x ^ (s l) * expWeight j * (s l : ℂ)^j
    let M := Matrix.blockDiagonal (fun i : Y₁ × W × I₁ => retainedMatrix F₁ m J (polyMul
      (phaseCoupling K (scalarWeights S₁ (allowedLabels β Λ) χ (r + δ) i)
        (phase S₁ (rowForm E) ((ρ + Δ) i.2)))))
    R ^ 18 * (V * M * A - w.U₀ l).rank ≤ Fintype.card X := by
  intro b E ρ r K bound
  obtain ⟨C,D',cd,dc,cl,dl,hs,hr⟩ := subbox_basis u A₀ res s d Λ label D₀ hv hres origin side hside hsN ho h
    R hJ hd budget hU hρ hh V A hAV hVA hV hA
  refine ⟨C,D',cd,dc,cl,dl,?_⟩
  intro t w
  refine ⟨hs,?_⟩
  intro l mask hl Δ δ χ M
  let z := fun p : Y₁ × W × I₁ => latticeSymbol Λ label A₀ D₀ (fun j => (u.e j).1) res h (s l) (d l p.2) p.1
  obtain ⟨B,hB,hc⟩ := uniformBound (fun p => Complex.exp (z p).1)
  obtain ⟨L,hL,hz⟩ := uniformBound (fun p : (Y₁ × W × I₁) × (P₁ ⊕ (α → β)) => (z p.1).2 p.2)
  obtain ⟨Z,hZ,hx⟩ := uniformBound
    (fun p : I₁ × ((P₁ → ZMod N) × W) × ↥S₁ => (w.x l mask p.1 p.2.1 p.2.2 : ℂ))
  have ht : w.B₀ = fun _ => h := funext hu
  obtain ⟨L₀,E₀,hm,hrank,herr⟩ := hr l mask hl B L 0 Z (zero_le_one.trans hB) hL
    le_rfl (zero_le_one.trans hZ) (fun i y j => hx (i,y,j))
    (fun y j i => by rw [ht, sub_self, norm_zero]) hc (fun p i => hz (p,i))
  have he : E₀ = 0 := by
    ext x y
    simpa using herr x y
  rw [hm, he, add_zero, add_sub_cancel_left]
  exact hrank

end Q484.Corners
