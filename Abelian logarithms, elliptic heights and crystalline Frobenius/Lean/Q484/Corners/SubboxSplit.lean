import Q484.Corners.SubboxExact
import Q484.Corners.JointPerturb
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

local notation "G₁" => (α × (β × γ))

variable (u : CosetInputs Ξ X D ↥(allSelections α (β × γ)) ((↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N) × W) k m J d₀ N (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) q)
    (A₀ : Matrix (α → γ) (Fin n₀) ℤ) (res : D → (α → γ) → ZMod N) (s : Ξ → ℤ)
    (d : Ξ → W × (Fin k → Fin N) → (α × (β × γ)) → ℤ)

variable (Λ : Set ((α → γ) → ZMod N)) (label : u.Λ ≃ ↥Λ)
local notation "I₁" => (Fin k → Fin N)
local notation "Y₁" => (Subtype (allowedLabels β Λ))
local notation "T₁" => (RetainedBox F₁ m J)
local notation "Ω₁" => (T₁ × Y₁ × W × I₁)

theorem subbox_split {K₀ : Type} [Field K₀] (τ : K₀ →+* ℂ) (Z : Ξ → Matrix X X K₀)
    (D₀ : Matrix (Fin n₀) (α → γ) ℤ) (hv : u.v₀ = fun _ t => ColumnMap N D₀ (label t).val)
    (hres : ∀ t, (label t).val - ColumnMap N A₀ (ColumnMap N D₀ (label t).val) = res (u.e t).1)
    (origin : W × I₁ → G₁ → ℤ) (side : ℕ) (hside : 0 < side) (hsN : side ≤ N)
    (ho : ∀ i j : W × I₁, i.1 = j.1 →
      (∀ r, (i.2 r).val / side = (j.2 r).val / side) → origin i = origin j) (h : Fin n₀ → ℂ)
    (hu : ∀ j, u.B₀ j = h) (R : ℕ) (hR : 0 < R) (hJ : 0 < J) (hd : 0 < (F₁ᶜ).card)
    (budget : R ^ 18 * ((F₁ᶜ).card * (Fintype.card β ^ Fintype.card α * m)) ≤ J)
    {U H : ℝ} (hU : 1 ≤ U) (hρ : ∀ i x, ‖(origin i x : ℂ)‖ ≤ U)
    (hh : ∀ g, ‖∑ i, (A₀ g i : ℂ) * h i‖ ≤ H)
    (V : Matrix X Ω₁ ℂ) (A : Matrix Ω₁ X ℂ) (hAV : A * V = 1) (hVA : V * A = 1)
    {v a : ℝ} (hV : ∀ i j, ‖V i j‖ ≤ v) (hA : ∀ i j, ‖A i j‖ ≤ a) :
    let b := matchingEquiv β Λ label W
    let E := fun (f : (α → γ) → ℂ) => expandMatrix (fullSelectionIndices α (β × γ))
      (fullDirectionMatrix β f)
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
    let M := fun f => Matrix.blockDiagonal (fun i : Y₁ × W × I₁ => retainedMatrix F₁ m J (polyMul
      (phaseCoupling K (scalarWeights S₁ (allowedLabels β Λ) χ (r + δ) i)
        (phase S₁ (rowForm (E f)) ((ρ + Δ) i.2)))))
    ∀ (h' : (α → γ) → ℂ) (P ε : ℝ) (r₁ : ℕ), 0 ≤ P → 1 ≤ H → 0 ≤ ε →
    (∀ i (q : ↥S₁), ‖∏ j ∈ q.val, (ρ + Δ) i j‖ ≤ P) →
    (∀ g, ‖h' g‖ ≤ H) →
    (∀ g, ‖h' g - ∑ i, (A₀ g i : ℂ) * h i‖ ≤ ε) →
    ((Z l).map τ - V * M h' * A).rank ≤ r₁ →
    let L := max 1 (‖(s l : ℂ)‖ * (Fintype.card ↥S₁ * (P * H)))
    let η := ‖(s l : ℂ)‖ * (Fintype.card ↥S₁ * (P * ε))
    ∃ L₁ E₁ : Matrix X X ℂ, (Z l).map τ = w.U₀ l + L₁ + E₁ ∧
      L₁.rank ≤ r₁ + Fintype.card X / R^18 ∧
      ∀ i j, ‖E₁ i j‖ ≤ (Fintype.card Ω₁ : ℝ)^2 * v * a *
        (1 * K * (max 1 ((Fintype.card (P₁ ⊕ (α → β)) : ℝ) * L))^K * η) := by
  intro b E ρ r K bound
  obtain ⟨C,D',cd,dc,cl,dl,hs,hr⟩ := subbox_exact u A₀ res s d Λ label D₀ hv hres origin side hside hsN ho h
    hu R hJ hd budget hU hρ hh V A hAV hVA hV hA
  refine ⟨C,D',cd,dc,cl,dl,?_⟩
  intro t w
  refine ⟨hs,?_⟩
  intro l mask hl Δ δ χ M h' P ε r₁ hP hH hε hp hh' he hZ L η
  let h₀ := fun g => ∑ i, (A₀ g i : ℂ) * h i
  let c := fun i : Y₁ × W × I₁ => ∑ q : ↥S₁, (∏ j ∈ q.val, (r + δ) i.2 j) * i.1.val q
  have h₀r : (V * M h₀ * A - w.U₀ l).rank ≤ Fintype.card X / R^18 := by
    apply (Nat.le_div_iff_mul_le (pow_pos hR 18)).mpr
    rw [Nat.mul_comm]
    exact hr l mask hl
  have out := jointPerturb m J (s l) c (fun i => (ρ + Δ) i.2) h₀ h' V A v a P H ε
    hV hA hP hH hε (fun i => hp i.2) hh hh' he τ (Z l) (w.U₀ l) r₁
    (Fintype.card X / R^18) 0 hZ
    ⟨V * M h₀ * A - w.U₀ l, 0, by simp only [add_zero]; abel, h₀r, by simp⟩
  simpa only [zero_add] using out

end Q484.Corners


