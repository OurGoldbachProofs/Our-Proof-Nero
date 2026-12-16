import Q484.Corners.InstallAtoms
import Q484.Compression.AssembleGlobal
noncomputable section
namespace Q484.Corners
open Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {α β γ W Ξ X D : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype D] [DecidableEq D]
    {N n₀ k m J d₀ : ℕ} [NeZero N] {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]


variable (u : GlobalInputs Ξ X D ↥(allSelections α (β × γ)) ((↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N) × W) k m J d₀ N (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) q)
    (eγ : (α → γ) ≃ Fin n₀) (s : Ξ → ℤ)
    (d : Ξ → W × (Fin k → Fin N) → (α × (β × γ)) → ℤ)

theorem installed_bounds (l : Ξ) (B : ℕ) (hB : 1 ≤ B)
    (hd : ∀ i j, (d l i j).natAbs ≤ B) (hs : (s l).natAbs ≤ 1) :
    let v := installAtoms u eγ s d
    (∀ mask i w a, (v.x l mask i w a).natAbs ≤ B ^ Fintype.card α) ∧
    (∀ w a j, ‖v.proper w a j‖ ≤ 1) ∧
    (∀ w a, (v.scalar w a).re = 0) ∧
    (∀ w a j i, (v.Δ w a j i).natAbs ≤ 1) := by
  intro v
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro mask i w a
    change (s l * productWeight (d l (w.2,i)) a).natAbs ≤ _
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul hs
      (productWeight_bound _ B hB (hd (w.2,i)) a)).trans (by simp)
  · intro w a j
    cases j with
    | inl q =>
      change ‖properDelta ℂ a q‖ ≤ 1
      unfold properDelta
      split <;> simp
    | inr f =>
      change ‖(0 : ℂ)‖ ≤ 1
      simp
  · intro w a
    change (Complex.log (ZMod.stdAddChar
      (∑ q : ↥((fullSelectionIndices α (β × γ))ᶜ), properDelta (ZMod N) a q * w.1 q))).re = 0
    rw [Complex.log_re, ZMod.stdAddChar_apply, Circle.norm_coe, Real.log_one]
  · intro w a j i
    change (fullDelta ℤ a ((collapsedEquiv ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) j) (eγ.symm i)).natAbs ≤ 1
    unfold fullDelta
    split <;> simp

end Q484.Corners
