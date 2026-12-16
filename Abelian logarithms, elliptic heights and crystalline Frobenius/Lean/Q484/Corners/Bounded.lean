import Q484.Corners.CornerBound
import Q484.Corners.FusedBound
import Q484.Corners.SignedBoxes

noncomputable section
namespace Q484.Corners
open Q484.Compression
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

def cornerEntryBound (α β γ : Type*) [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    (m J : ℕ) (U H : ℝ) : ℝ :=
  let full := fullSelectionIndices α (β × γ)
  let F := collapsedFull ↥(fullᶜ) (α → β)
  let K := max 1 (max (U ^ Fintype.card α)
    ((Fintype.card ↥full : ℝ) * U ^ Fintype.card α * H))
  (max 1 ((Fintype.card (↥(fullᶜ) ⊕ (α → β)) : ℝ) * K)) ^
    (J + F.card * (m-1) - 1)

section
variable {α β γ I : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    [Fintype I] [DecidableEq I]

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
theorem joint_phase_bound (e : I → Equiv.Perm Λ) (ρ : I → α × (β × γ) → ℂ) (h : (α → γ) → ℂ)
    (m J R : ℕ) (hJ : 0 < J)
    (hd : 0 < ((collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β))ᶜ).card)
    (budget : R ^ 18 * (((collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ)
      (α → β))ᶜ).card * (Fintype.card β ^ Fintype.card α * m)) ≤ J)
    {U H : ℝ} (hU : 1 ≤ U) (hρ : ∀ i x, ‖ρ i x‖ ≤ U)
    (hh : ∀ g, ‖h g‖ ≤ H) :
    let F := collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)
    let X := RetainedBox F m J
    let E := expandMatrix (fullSelectionIndices α (β × γ)) (fullDirectionMatrix β h)
    let M := fun (r : I → α × (β × γ) → ℂ) (n : ℕ) (w : Λ × I → ℕ → ℂ) =>
      Matrix.blockDiagonal (fun i : Λ × I => retainedMatrix F m J (polyMul
        (phaseCoupling n (w i) (phase (allSelections α (β × γ)) (rowForm E) (r i.2)))))
    ∃ L D : Matrix (X × (Λ × I)) (X × (Λ × I)) ℂ,
    L * D = 1 ∧ D * L = 1 ∧
    (∀ x y, ‖L x y‖ ≤ cornerEntryBound α β γ m J U H) ∧
    (∀ x y, ‖D x y‖ ≤ cornerEntryBound α β γ m J U H) ∧
    (∀ Z : Matrix I I ℂ, (∀ i j, Z i j ≠ 0 → ρ i = ρ j ∧ e i = e j) →
      D * registerShift X (registerShift Λ Z) * L = registerShift X (registerShift Λ Z)) ∧
    ∀ (Δ : I → α × (β × γ) → ℂ) (n : ℕ) (w : Λ × I → ℕ → ℂ),
    R ^ 18 * (M (ρ + Δ) n (w ∘ labelPerm e) - L * M Δ n w * D).rank ≤
      Fintype.card (X × (Λ × I)) := by
  intro F X E M
  obtain ⟨cd,dc,hs,hr⟩ := global_phase (fun i : Λ × I => ρ i.2) h m J R hJ hd budget
  obtain ⟨a,b,c,d⟩ := fuse e _ _ cd dc
  let B := cornerEntryBound α β γ m J U H
  have hb : 0 ≤ B := by
    unfold B cornerEntryBound
    exact pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have hc := corner_both_bound ρ h m J hU hρ hh
  let C₀ := fun i : Λ × I => retainedMatrix F m J (subEnd (directionalCorner (ρ i.2) h))
  let D₀ := fun i : Λ × I => retainedMatrix F m J (subEnd (directionalCorner (-ρ i.2) h))
  have bounds := fuse_bound e (Matrix.blockDiagonal C₀) (Matrix.blockDiagonal D₀) B B
    (fused_block_bound C₀ B hb (fun i x y => (hc i.2 x y).1))
    (fused_block_bound D₀ B hb (fun i x y => (hc i.2 x y).2))
  refine ⟨_,_,a,b,bounds.1,bounds.2,?_,?_⟩
  · intro Z hz
    apply c Z (fun i j hij => (hz i j hij).2)
    apply hs
    intro i j hij
    refine (hz i.2 j.2 ?_).1
    intro hzero
    exact hij (by simp [registerShift, hzero])
  · intro Δ n w
    let A := fun i : Λ × I => retainedMatrix F m J (polyMul
      (phaseCoupling n (w i) (phase (allSelections α (β × γ)) (rowForm E) (Δ i.2))))
    rw [show M Δ n w = Matrix.blockDiagonal A from rfl, d A (M (ρ + Δ) n (w ∘ labelPerm e))]
    exact hr (fun i => Δ i.2) n (w ∘ labelPerm e)


end

section
variable {α β γ I : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    [Fintype I] [DecidableEq I]

open scoped Classical
theorem physical_phase_bound {N : ℕ} [NeZero N]
    (P : (↥(allSelections α (β × γ)) → ZMod N) → Prop)
    (hp : maximalCondition (allSelections α (β × γ)) P)
    (r : I → α × (β × γ) → ZMod N) (ρ : I → α × (β × γ) → ℂ) (h : (α → γ) → ℂ)
    (m J R : ℕ) (hJ : 0 < J)
    (hd : 0 < ((collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β))ᶜ).card)
    (budget : R ^ 18 * (((collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ)
      (α → β))ᶜ).card * (Fintype.card β ^ Fintype.card α * m)) ≤ J)
    {U H : ℝ} (hU : 1 ≤ U) (hρ : ∀ i x, ‖ρ i x‖ ≤ U)
    (hh : ∀ g, ‖h g‖ ≤ H) :
    let Λ := Subtype P
    let S := allSelections α (β × γ)
    let F := collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)
    let X := RetainedBox F m J
    let E := expandMatrix (fullSelectionIndices α (β × γ)) (fullDirectionMatrix β h)
    let M := fun (r : I → α × (β × γ) → ℂ) (n : ℕ) (w : Λ × I → ℕ → ℂ) =>
      Matrix.blockDiagonal (fun i : Λ × I => retainedMatrix F m J (polyMul
        (phaseCoupling n (w i) (phase (allSelections α (β × γ)) (rowForm E) (r i.2)))))
    ∃ L D : Matrix (X × (Λ × I)) (X × (Λ × I)) ℂ,
    L * D = 1 ∧ D * L = 1 ∧
    (∀ x y, ‖L x y‖ ≤ cornerEntryBound α β γ m J U H) ∧
    (∀ x y, ‖D x y‖ ≤ cornerEntryBound α β γ m J U H) ∧
    (∀ Z : Matrix I I ℂ, (∀ i j, Z i j ≠ 0 → ρ i = ρ j ∧ r i = r j) →
      D * registerShift X (registerShift Λ Z) * L = registerShift X (registerShift Λ Z)) ∧
    ∀ (Δ : I → α × (β × γ) → ℂ) (δ : I → α × (β × γ) → ZMod N) (n : ℕ) (χ : I → ZMod N → ℕ → ℂ),
    R ^ 18 * (M (ρ + Δ) n (scalarWeights S P χ (r + δ)) - L * M Δ n (scalarWeights S P χ δ) * D).rank ≤
      Fintype.card (X × (Λ × I)) := by
  intro Λ S F X E M
  let e := fun i => finitePerm S (r i) P hp (allSelections_down α (β × γ))
  obtain ⟨L,D,cd,dc,hL,hD,hs,hr⟩ := joint_phase_bound e ρ h m J R hJ hd budget hU hρ hh
  refine ⟨L,D,cd,dc,hL,hD,?_,?_⟩
  · intro Z hz
    apply hs
    intro i j hij
    exact ⟨(hz i j hij).1, congrArg (fun x => finitePerm S x P hp
      (allSelections_down α (β × γ))) (hz i j hij).2⟩
  · intro Δ δ n χ
    rw [scalar_localize S P hp (allSelections_down α (β × γ)) r δ χ]
    exact hr Δ n (scalarWeights S P χ δ)


end

section
open Q484.Smooth
open scoped Classical
variable {α β γ L W I : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {N n₀ : ℕ} [NeZero N] (Λ : Set ((α → γ) → ZMod N))
    (label : L ≃ ↥Λ) (eγ : (α → γ) ≃ Fin n₀)

local notation "S" => (allSelections α (β × γ))
set_option quotPrecheck false
local notation "P" => ↥((fullSelectionIndices α (β × γ))ᶜ)
local notation "F" => (collapsedFull P (α → β))
local notation "Y" => (Subtype (allowedLabels β Λ))
local notation "G" => (α × (β × γ))

theorem signed_boxes_bound (origin : W → G → ℤ) (h : (α → γ) → ℂ)
    (m J R : ℕ) (hJ : 0 < J) (hd : 0 < (Fᶜ).card)
    (budget : R ^ 18 * ((Fᶜ).card * (Fintype.card β ^ Fintype.card α * m)) ≤ J)
    {U H : ℝ} (hU : 1 ≤ U) (hρ : ∀ i x, ‖(origin i x : ℂ)‖ ≤ U)
    (hh : ∀ g, ‖h g‖ ≤ H) :
    let T := RetainedBox F m J
    let X := T × Y × W × I
    let E := expandMatrix (fullSelectionIndices α (β × γ)) (fullDirectionMatrix β h)
    let ρ := fun (i : W × I) j => (origin i.1 j : ℂ)
    let r := fun (i : W × I) j => (origin i.1 j : ZMod N)
    let n := J + (F).card * (m-1)
    ∃ C D : Matrix X X ℂ, C * D = 1 ∧ D * C = 1 ∧
    (∀ x y, ‖C x y‖ ≤ cornerEntryBound α β γ m J U H) ∧
    (∀ x y, ‖D x y‖ ≤ cornerEntryBound α β γ m J U H) ∧
    (∀ Z : Matrix (W × I) (W × I) ℂ, (∀ i j, Z i j ≠ 0 → i.1 = j.1) →
      D * registerShift T (registerShift Y Z) * C = registerShift T (registerShift Y Z)) ∧
    ∀ (s : ℤ) (d : W × I → G → ℤ),
    let Δ := fun i j => (d i j : ℂ)
    let δ := fun i j => (d i j : ZMod N)
    let χ := fun (_ : W × I) (x : ZMod N) (j : ℕ) =>
      ZMod.stdAddChar x ^ s * expWeight j * (s : ℂ)^j
    let M := Matrix.blockDiagonal (fun i : Y × W × I => retainedMatrix F m J (polyMul
      (phaseCoupling n (scalarWeights S (allowedLabels β Λ) χ (r + δ) i)
        (phase S (rowForm E) ((ρ + Δ) i.2)))))
    let z := fun i : Y × W × I => signedAtom Λ label eγ h s (d i.2) i.1
    let B := Matrix.blockDiagonal (fun i => retainedMatrix F m J (polyMul
      (phaseCoupling n (fun j => Complex.exp (z i).1 * expWeight j) (phaseLinear (z i).2))))
    R ^ 18 * (M - C * B * D).rank ≤ Fintype.card X := by
  intro T X E ρ r n
  obtain ⟨C,D,cd,dc,hL,hD,hs,hr⟩ := physical_phase_bound (allowedLabels β Λ)
    (allowedLabels_maximal β Λ) r ρ h m J R hJ hd budget hU (fun i x => hρ i.1 x) hh
  refine ⟨C,D,cd,dc,hL,hD,?_,?_⟩
  · intro Z hz
    apply hs
    intro i j hij
    simp only [ρ, r, hz i j hij, and_self]
  · intro s d Δ δ χ M z B
    have hb : B = Matrix.blockDiagonal (fun i : Y × W × I => retainedMatrix F m J (polyMul
        (phaseCoupling n (scalarWeights S (allowedLabels β Λ) χ δ i)
          (phase S (rowForm E) (Δ i.2))))) := by
      apply congrArg Matrix.blockDiagonal
      funext i
      apply congrArg (fun p => retainedMatrix F m J (polyMul p))
      exact signedAtom_eq Λ label eγ h s (d i.2) i.1 n
    rw [hb]
    exact hr Δ δ n χ


end

end Q484.Corners



