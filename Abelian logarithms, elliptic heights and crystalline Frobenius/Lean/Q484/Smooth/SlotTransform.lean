import Q484.Smooth.SlotPattern

namespace Q484.Smooth
open Q484.Corners
noncomputable section
variable {κ R Ξ W E : Type} [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
    [AddCommMonoid E] [Module ℂ E] {k d N : ℕ} (slot : Fin k ↪ R)
    (M : Fin k → Matrix (Fin d) κ ℂ) (q₀ : (Fin k → Fin d) → E)

def slotTransform (scale : ℂ) (a : Fin k → κ) : E :=
  scale • ∑ b : Fin k → Fin d, (∏ t, M t (b t) (a t)) • q₀ b

theorem slotTransform_phase
    (Δ : Ξ → Finset (Fin k) → (Fin k → Fin N) → W → Fin k → κ → ℤ)
    (ξ : Ξ) (s : Finset (Fin k)) (i : Fin k → Fin N) (w : W)
    (scale : ℂ) (z : R → Fin d → ℂ)
    (hz : ∀ t b, z (slot t) b = ∑ a, M t b a * (Δ ξ s i w t a : ℂ)) :
    scale • (∑ b : Fin k → Fin d,
        (∏ r, ((slotPattern slot (fun _ => id) b r).map (z r)).getD 1) • q₀ b) =
      ∑ a, (maskedWeight Δ ξ s i w a : ℂ) • slotTransform M q₀ scale a := by
  simp only [slotTransform, slotPattern_prod, id_eq, hz, maskedWeight, Int.cast_prod]
  have hsum (b : Fin k → Fin d) :
      (∏ t, ∑ a, M t (b t) a * (Δ ξ s i w t a : ℂ)) =
      ∑ a : Fin k → κ, ∏ t, M t (b t) (a t) * (Δ ξ s i w t (a t) : ℂ) :=
    Fintype.prod_sum (fun t a => M t (b t) a * (Δ ξ s i w t a : ℂ))
  simp_rw [hsum]
  simp only [Finset.prod_mul_distrib, Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [smul_smul]
  congr 1
  ring

end
end Q484.Smooth

