import Q484.Smooth.GlobalShiftActive
import Q484.Smooth.GlobalShiftIdealBound
import Q484.Smooth.GlobalShiftMagnitude

namespace Q484.Smooth

theorem globalShift_active_bound {α β G K : Type} [Group G] [Fintype G] [DecidableEq G] [Field K]
    {d N k n m : ℕ} [NeZero N] (τ : K →+* ℂ) (J : ℕ)
    (χ : α × β → G → G →* Kˣ) (q : α × β → G → Fin d → ZMod N)
    (hq : ∀ r, Function.Bijective (q r)) (M : α × β → Matrix (Fin d) (Fin d) ℂ)
    (e : Fin n ≃ α × β × Fin d) (ι : Fin k ↪ Fin n) (u : Fin k → ℤ)
    (hu : ∀ j, (u j).natAbs ≤ m)
    {B : ℝ} (hM : ∀ a i j, ‖M a i j‖ ≤ B)
    (r : α × β) (x y : JetIndex d J × G) :
    ‖globalShiftIdeal τ J χ q hq M e (activeShift ι u) r x y‖ ≤
      Real.exp ((m : ℝ) * (d^2 * B)) := by
  refine globalShiftIdeal_bound τ J χ q hq M e (activeShift ι u) ?_ r x y
  intro a
  have hm := globalShiftMatrixMagnitude (M a)
    (fun j => -activeShift ι u (e.symm (a.1,a.2,j))) (Nat.cast_nonneg m)
    (fun j => by rw [Int.cast_neg, norm_neg]; exact activeShift_norm ι u hu _) (hM a)
  simp only [Int.cast_neg] at hm
  exact hm.trans (le_of_eq (by ring))

end Q484.Smooth
