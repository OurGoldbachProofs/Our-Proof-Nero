import Q484.PositiveSection.LetterIdealSize
import Q484.Smooth.GlobalShiftActiveBound

namespace Q484.PositiveSection
open Q484.Smooth Q484.Scales Filter

def RegisterBound (d d₀ m : ℕ) (B : ℝ) : Prop :=
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧
      B₀ + 1 ≤ (2 : ℝ)^((m : ℝ) * smoothR m^(d₀-4)) ∧
      ∀ {β G K I : Type} [Group G] [Fintype G] [DecidableEq G] [Field K]
        {k N r : ℕ} [NeZero N] (τ : K →+* ℂ) (J : ℕ)
        (χ : Fin k × β → G → G →* Kˣ) (q : Fin k × β → G → Fin d → ZMod N)
        (hq : ∀ a, Function.Bijective (q a))
        (M : Fin k → Matrix (Fin d) (Fin d) ℂ) (hM : ∀ a i j, ‖M a i j‖ ≤ B)
        (idx : Fin r ≃ Fin k × β × Fin d) (pick : I → Fin k ↪ Fin r)
        (t : I) (z : Fin k → ℤ), (∀ a, (z a).natAbs ≤ m) →
        ∀ a i j, ‖globalShiftIdeal τ J χ q hq (fun a => M a.1) idx
          (activeShift (pick t) z) a i j‖ ≤ B₀

theorem registerPhysicalBound (d : ℕ) {d₀ : ℕ} (hd₀ : 4 < d₀)
    {B : ℝ} (hB : 1 ≤ B) :
    ∀ᶠ m : ℕ in atTop, RegisterBound d d₀ m B := by
  have hC : 0 ≤ (d : ℝ)^2 * B := mul_nonneg (sq_nonneg _) (zero_le_one.trans hB)
  filter_upwards [letterIdealSizeScale hC (show 0 < d₀-4 by omega)] with m hm
  refine ⟨_,hm.1,hm.2,?_⟩
  intro β G K I _ _ _ _ k N r _ τ J χ q hq M hM idx pick t z hz a i j
  simpa only [mul_comm (m : ℝ)] using
    globalShift_active_bound τ J χ q hq (fun a => M a.1) idx (pick t) z hz
      (fun a => hM a.1) a i j

end Q484.PositiveSection
