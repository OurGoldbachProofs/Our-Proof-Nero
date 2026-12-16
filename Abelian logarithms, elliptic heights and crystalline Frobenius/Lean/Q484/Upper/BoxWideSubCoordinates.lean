import Q484.Corners.BoxLetter
import Q484.Corners.BoxRegisterBound
import Q484.Upper.BoxWideInstalledCoordinates
noncomputable section
namespace Q484.Upper
variable {Pwide : ℝ}
open Q484.Corners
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

variable (u : BoxInputs Ξ X D ↥(allSelections α (β × γ)) ((↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N) × W) k m J d₀ N (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) q)
    (A₀ : Matrix (α → γ) (Fin n₀) ℤ) (res : D → (α → γ) → ZMod N) (s : Ξ → ℤ)
    (d : Ξ → W × (Fin k → Fin N) → (α × (β × γ)) → ℤ)

variable (Λ : Set ((α → γ) → ZMod N)) (label : u.Λ ≃ ↥Λ)
local notation "I₁" => (Fin k → Fin N)
local notation "Y₁" => (Subtype (allowedLabels β Λ))
local notation "T₁" => (RetainedBox F₁ m J)
local notation "Ω₁" => (T₁ × Y₁ × W × I₁)

theorem boxWideSubCoordinates {K₀ : Type} [Field K₀] (τ : K₀ →+* ℂ) (Z : Ξ → Matrix X X K₀)
    (D₀ : Matrix (Fin n₀) (α → γ) ℤ) (hv : u.v₀ = fun _ t => ColumnMap N D₀ (label t).val)
    (hres : ∀ t, (label t).val - ColumnMap N A₀ (ColumnMap N D₀ (label t).val) = res (u.e t).1)
    (origin : W × I₁ → G₁ → ℤ) (mat : Ξ → Matrix (W × I₁) (W × I₁) ℂ)
    (hsupp : ∀ l i j, mat l i j ≠ 0 → origin i = origin j)
    (hletter : ∀ l f, u.letter l = Sum.inl f → f = boxRegister (P₁ → ZMod N) (mat l)) (h : Fin n₀ → ℂ)
    (hu : ∀ j, u.B₀ j = h) (R : ℕ) (hR : 2 ≤ R) (hJ : 0 < J) (hd : 0 < (F₁ᶜ).card)
    (budget : R ^ 18 * ((F₁ᶜ).card * (Fintype.card β ^ Fintype.card α * m)) ≤ J)
    {U H : ℝ} (hU : 1 ≤ U) (hρ : ∀ i x, ‖(origin i x : ℂ)‖ ≤ U)
    (hh : ∀ g, ‖∑ i, (A₀ g i : ℂ) * h i‖ ≤ H)
    (V : Matrix X Ω₁ ℂ) (A : Matrix Ω₁ X ℂ) (hAV : A * V = 1) (hVA : V * A = 1)
    {v a : ℝ} (hV : ∀ i j, ‖V i j‖ ≤ v) (hA : ∀ i j, ‖A i j‖ ≤ a) (admissible : Ξ → Prop) (tol : ℝ) (htol : 0 ≤ tol)
    {R₀ z : ℝ} (hR₀ : 12 ≤ R₀) (hz : 0 ≤ z) (hv₀ : 0 ≤ v) (hb : 0 ≤ (cornerEntryBound α β γ m J U H)) (ha : 0 ≤ a)
    (hmat : (m:ℝ) ≤ Pwide ∧ ∀ l i j, ‖mat l i j‖ ≤ 2^(Pwide*R₀^z))
    (hX : (Fintype.card X : ℝ) ≤ 2^((m:ℝ)*R₀^z))
    (uv : v ≤ 2^((m:ℝ)*R₀^z)) (ub : (cornerEntryBound α β γ m J U H) ≤ 2^((m:ℝ)*R₀^z)) (ua : a ≤ 2^((m:ℝ)*R₀^z))
    (hs : (Fintype.card (P₁ ⊕ (α → β)) : ℝ) ≤ 2^(R₀^z))
    (hκ : (Fintype.card ↥S₁ : ℝ) ≤ 2^(R₀^z))
    (hH : 1 ≤ H) (hH' : H ≤ 2^(R₀^z))
    (hj : (J:ℝ) ≤ m*R₀^z) (hf : ((F₁).card:ℝ) ≤ R₀^z)

    (B : ℕ) (hB : 1 ≤ B) (hB' : ((B^Fintype.card α:ℕ):ℝ) ≤ 2^(R₀^z))
    (M : Fin n₀ → ℕ) (hM : ∀ g i, (A₀ g i).natAbs ≤ M i)
    (hm : 4 ≤ m) (hpoly : (m:ℝ)*R₀^z ≤ ((m^3:ℕ):ℝ))
    (hl : u.L₀ ≤ 2^(m^4)) (he : (2:ℝ)^(-(m:ℝ)^4)/3 ≤ u.ε)
    (l₀ : Ξ) (hd₀ : ∀ l i j, (d l i j).natAbs ≤ B) (hsign : ∀ l, (s l).natAbs ≤ 1)
    (hr : R₀ ≤ R) :
    let b := matchingEquiv β Λ label W
    let E := fun (f : (α → γ) → ℂ) => expandMatrix (fullSelectionIndices α (β × γ))
      (fullDirectionMatrix β f)
    let ρ := fun (p : W × I₁) j => (origin p j : ℂ)
    let r := fun (p : W × I₁) j => (origin p j : ZMod N)
    let K := J + (F₁).card * (m-1)
    let bound := cornerEntryBound α β γ m J U H
    (∀ l, admissible l → ∀ f, u.letter l = Sum.inl f →
      2 * R^3 * ((Z l).map τ - V * registerShift T₁
        (registerShift Y₁ (mat l)) * A).rank ≤ Fintype.card X) →
    (∀ l, admissible l → ∀ mask, u.letter l = Sum.inr mask →
    let Δ := fun i j => (d l i j : ℂ)
    let δ := fun i j => (d l i j : ZMod N)
    let χ := fun (_ : W × I₁) (x : ZMod N) (j : ℕ) =>
      ZMod.stdAddChar x ^ (s l) * expWeight j * (s l : ℂ)^j
    let M := fun f => Matrix.blockDiagonal (fun i : Y₁ × W × I₁ => retainedMatrix F₁ m J (polyMul
      (phaseCoupling K (scalarWeights S₁ (allowedLabels β Λ) χ (r + δ) i)
        (phase S₁ (rowForm (E f)) ((ρ + Δ) i.2)))))
    ∃ (h' : (α → γ) → ℂ) (P ε : ℝ), 0 ≤ P ∧ 1 ≤ H ∧ 0 ≤ ε ∧
    (∀ i (q : ↥S₁), ‖∏ j ∈ q.val, (ρ + Δ) i j‖ ≤ P) ∧
    (∀ g, ‖h' g‖ ≤ H) ∧
    (∀ g, ‖h' g - ∑ i, (A₀ g i : ℂ) * h i‖ ≤ ε) ∧
    2 * R^3 * ((Z l).map τ - V * M h' * A).rank ≤ Fintype.card X ∧
    let L := max 1 (‖(s l : ℂ)‖ * (Fintype.card ↥S₁ * (P * H)))
    let η := ‖(s l : ℂ)‖ * (Fintype.card ↥S₁ * (P * ε))
    (Fintype.card Ω₁ : ℝ)^2 * v * a *
      (1 * K * (max 1 ((Fintype.card (P₁ ⊕ (α → β)) : ℝ) * L))^K * η) ≤ tol) →
    ∃ w : BoxInputs Ξ X D ↥S₁ ((P₁ → ZMod N) × W) k m J d₀ N F₁ q,
    (∀ l mask i p g, (w.x l mask i p g).natAbs ≤ B ^ Fintype.card α) ∧
    (∀ p g j i, (w.Δ p g j i).natAbs ≤ M i) ∧
    (∀ p g j, ‖w.proper p g j‖ ≤ 1) ∧
    (∀ p g x, (w.scalar p g x).re = 0) ∧
    w.L₀ ≤ 2^(m^4) ∧ (2:ℝ)^(-(m:ℝ)^4)/3 ≤ w.ε ∧
    w.a₁ ≤ 2^(m^4) ∧ w.b₁ ≤ 2^(m^4) ∧
    (∀ l, admissible l → ∃ L E : Matrix X X ℂ, (Z l).map τ = w.U₀ l + L + E ∧
      L.rank ≤ Fintype.card X / R^3 ∧
      (∀ i j, ‖w.U₀ l i j‖ ≤ (2:ℝ)^(Pwide*R₀^(2*(z+1)+1))) ∧ ∀ i j, ‖E i j‖ ≤ tol) ∧
    ((Fintype.card X / R^3:ℕ):ℝ)*R₀^3 ≤ Fintype.card X ∧
    (∀ l T, w.letter l = Sum.inl T → ∀ i j, ‖T i j‖ ≤ 2^(Pwide*R₀^z)) := by
  intro b E ρ r K bound left right
  obtain ⟨C,D',cd,dc,cl,dl,hsplit⟩ := box_letter u A₀ res s d Λ label τ Z D₀ hv hres origin mat hsupp h
    hu R hR hJ hd budget hU hρ hh V A hAV hVA hV hA admissible tol htol
      (fun l hl f hf => ⟨hletter l f hf, left l hl f hf⟩) right
  refine ⟨installBoxLattice (installBoxBasis u b V A C D' hAV hVA dc cd hV hA cl dl) A₀ res s d,?_⟩
  have hf₀ : ∀ l T, u.letter l = Sum.inl T → ∀ i j, ‖T i j‖ ≤ 2^(Pwide*R₀^z) := by
    intro l T ht
    rw [hletter l T ht]
    exact boxRegister_bound _ (mat l) (by positivity) (hmat.2 l)
  exact boxWideInstalledCoordinates hmat.1 u A₀ res s d Λ label V A hAV hVA hV hA C D' cd dc cl dl
    hR₀ hz hv₀ hb ha hf₀ hX uv ub ua hs hκ hH hH' hj hf h hu hh B hB hB' M hM hm hpoly hl he
    l₀ hd₀ hsign τ Z admissible R hr tol hsplit

end Q484.Upper




