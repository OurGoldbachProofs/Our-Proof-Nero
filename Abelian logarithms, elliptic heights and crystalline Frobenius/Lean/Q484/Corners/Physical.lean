import Q484.Corners.Joint
import Q484.Corners.Scalar
import Q484.Compression.PhaseRank
import Q484.Compression.LocalRank

noncomputable section
namespace Q484.Corners
open Q484.Compression MvPolynomial
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000

variable {α β γ I : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    [Fintype I] [DecidableEq I]

/- The last proper layers, summed over all registers. The corner can depend
on the box and the multiplication polynomial on the individual register. -/
open scoped Classical
theorem physical_phase {N : ℕ} [NeZero N]
    (P : (↥(allSelections α (β × γ)) → ZMod N) → Prop)
    (hp : maximalCondition (allSelections α (β × γ)) P)
    (r : I → α × (β × γ) → ZMod N) (ρ : I → α × (β × γ) → ℂ) (h : (α → γ) → ℂ)
    (m J R : ℕ) (hJ : 0 < J)
    (hd : 0 < ((collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β))ᶜ).card)
    (budget : R ^ 18 * (((collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ)
      (α → β))ᶜ).card * (Fintype.card β ^ Fintype.card α * m)) ≤ J) :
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
    (∀ Z : Matrix I I ℂ, (∀ i j, Z i j ≠ 0 → ρ i = ρ j ∧ r i = r j) →
      D * registerShift X (registerShift Λ Z) * L = registerShift X (registerShift Λ Z)) ∧
    ∀ (Δ : I → α × (β × γ) → ℂ) (δ : I → α × (β × γ) → ZMod N) (n : ℕ) (χ : I → ZMod N → ℕ → ℂ),
    R ^ 18 * (M (ρ + Δ) n (scalarWeights S P χ (r + δ)) - L * M Δ n (scalarWeights S P χ δ) * D).rank ≤
      Fintype.card (X × (Λ × I)) := by
  intro Λ S F X E M
  let e := fun i => finitePerm S (r i) P hp (allSelections_down α (β × γ))
  obtain ⟨L,D,cd,dc,hs,hr⟩ := joint_phase e ρ h m J R hJ hd budget
  refine ⟨L,D,cd,dc,?_,?_⟩
  · intro Z hz
    apply hs
    intro i j hij
    exact ⟨(hz i j hij).1, congrArg (fun x => finitePerm S x P hp
      (allSelections_down α (β × γ))) (hz i j hij).2⟩
  · intro Δ δ n χ
    rw [scalar_localize S P hp (allSelections_down α (β × γ)) r δ χ]
    exact hr Δ n (scalarWeights S P χ δ)

end Q484.Corners
