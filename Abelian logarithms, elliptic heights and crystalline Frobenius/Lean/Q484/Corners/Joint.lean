import Q484.Corners.Fusion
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
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
theorem joint_phase (e : I → Equiv.Perm Λ) (ρ : I → α × (β × γ) → ℂ) (h : (α → γ) → ℂ)
    (m J R : ℕ) (hJ : 0 < J)
    (hd : 0 < ((collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β))ᶜ).card)
    (budget : R ^ 18 * (((collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ)
      (α → β))ᶜ).card * (Fintype.card β ^ Fintype.card α * m)) ≤ J) :
    let F := collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)
    let X := RetainedBox F m J
    let E := expandMatrix (fullSelectionIndices α (β × γ)) (fullDirectionMatrix β h)
    let M := fun (r : I → α × (β × γ) → ℂ) (n : ℕ) (w : Λ × I → ℕ → ℂ) =>
      Matrix.blockDiagonal (fun i : Λ × I => retainedMatrix F m J (polyMul
        (phaseCoupling n (w i) (phase (allSelections α (β × γ)) (rowForm E) (r i.2)))))
    ∃ L D : Matrix (X × (Λ × I)) (X × (Λ × I)) ℂ,
    L * D = 1 ∧ D * L = 1 ∧
    (∀ Z : Matrix I I ℂ, (∀ i j, Z i j ≠ 0 → ρ i = ρ j ∧ e i = e j) →
      D * registerShift X (registerShift Λ Z) * L = registerShift X (registerShift Λ Z)) ∧
    ∀ (Δ : I → α × (β × γ) → ℂ) (n : ℕ) (w : Λ × I → ℕ → ℂ),
    R ^ 18 * (M (ρ + Δ) n (w ∘ labelPerm e) - L * M Δ n w * D).rank ≤
      Fintype.card (X × (Λ × I)) := by
  intro F X E M
  obtain ⟨cd,dc,hs,hr⟩ := global_phase (fun i : Λ × I => ρ i.2) h m J R hJ hd budget
  obtain ⟨a,b,c,d⟩ := fuse e _ _ cd dc
  refine ⟨_,_,a,b,?_,?_⟩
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

end Q484.Corners

