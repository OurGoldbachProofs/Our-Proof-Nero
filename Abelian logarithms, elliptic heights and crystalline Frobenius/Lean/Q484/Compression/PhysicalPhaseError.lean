import Q484.Compression.BlockEntryError
import Q484.Compression.CouplingError
import Q484.Compression.RetainedError

noncomputable section
namespace Q484.Compression
open Q484.Smooth
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000

theorem physical_phase_error {σ T X : Type} [Fintype σ] [DecidableEq σ]
    [Fintype T] [DecidableEq T]
    (full : Finset σ) (m J : ℕ)
    (C : Matrix X (RetainedBox full m J × T) ℂ)
    (R : Matrix (RetainedBox full m J × T) X ℂ)
    (z z' : T → ℂ × (σ → ℂ)) (a b B L E : ℝ)
    (hC : ∀ i j, ‖C i j‖ ≤ a) (hR : ∀ i j, ‖R i j‖ ≤ b)
    (hB : 0 ≤ B) (hL : 1 ≤ L) (hE : 0 ≤ E)
    (hc : ∀ t, ‖Complex.exp (z t).1‖ ≤ B)
    (heq : ∀ t, (z' t).1 = (z t).1)
    (hz : ∀ t i, ‖(z t).2 i‖ ≤ L) (hz' : ∀ t i, ‖(z' t).2 i‖ ≤ L)
    (he : ∀ t i, ‖(z' t).2 i - (z t).2 i‖ ≤ E)
    (x y : X) :
    let K := J + full.card * (m-1)
    let A := fun u : T → ℂ × (σ → ℂ) => C *
      Matrix.blockDiagonal (fun t => retainedMatrix full m J (polyMul
        (phaseCoupling K (fun j => Complex.exp (u t).1 * expWeight j)
          (phaseLinear (u t).2)))) * R
    ‖A z' x y - A z x y‖ ≤
      (Fintype.card (RetainedBox full m J × T) : ℝ)^2 * a * b *
        (B * K * (max 1 ((Fintype.card σ : ℝ) * L))^K * E) := by
  intro K A
  unfold A
  refine block_entry_error C R _ _ a b _ hC hR ?_ x y
  intro t i j
  rw [heq t]
  exact retained_error full m J _ _
    (coupling_error K (z t).1 (z t).2 (z' t).2 B L E (hc t) hB hL hE
      (hz t) (hz' t) (he t)) i j

end Q484.Compression
