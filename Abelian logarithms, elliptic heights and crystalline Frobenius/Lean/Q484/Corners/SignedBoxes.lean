import Q484.Corners.SignedAtom
import Q484.Corners.Physical
noncomputable section
namespace Q484.Corners
open Q484.Compression Q484.Smooth
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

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

theorem signed_boxes (origin : W → G → ℤ) (h : (α → γ) → ℂ)
    (m J R : ℕ) (hJ : 0 < J) (hd : 0 < (Fᶜ).card)
    (budget : R ^ 18 * ((Fᶜ).card * (Fintype.card β ^ Fintype.card α * m)) ≤ J) :
    let T := RetainedBox F m J
    let X := T × Y × W × I
    let E := expandMatrix (fullSelectionIndices α (β × γ)) (fullDirectionMatrix β h)
    let ρ := fun (i : W × I) j => (origin i.1 j : ℂ)
    let r := fun (i : W × I) j => (origin i.1 j : ZMod N)
    let n := J + (F).card * (m-1)
    ∃ C D : Matrix X X ℂ, C * D = 1 ∧ D * C = 1 ∧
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
  obtain ⟨C,D,cd,dc,hs,hr⟩ := physical_phase (allowedLabels β Λ)
    (allowedLabels_maximal β Λ) r ρ h m J R hJ hd budget
  refine ⟨C,D,cd,dc,?_,?_⟩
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

end Q484.Corners



