import Q484.Smooth.SlotResidue

namespace Q484.Smooth
open Q484.Corners

variable {K R G σ : Type} [Field K] [Fintype R] [DecidableEq R] {k d N J : ℕ} [NeZero N]
    (slot : Fin k ↪ R) (q : R → G → Fin d → ZMod N)
    (M : R → Matrix (Fin d) (Fin d) ℂ) (q₀ : (Fin k → Fin d) → ℂ × (σ → ℂ)) (scale : ℂ)

theorem slotNode_symbol (f : R → JetIndex d J × G) :
    (scale • (∑ b : Fin k → Fin d, (∏ r, ((slotPattern slot (fun _ => id) b r).map
        (simplexNode (M r) (q r (f r).2) (f r).1)).getD 1) • q₀ b)) =
      ∑ a : Fin k → Fin d, (∏ t, (slotLift slot q f t (a t) : ℂ)) •
        slotTransform (fun t => M (slot t)) q₀ scale a := by
  simpa only [maskedWeight, Int.cast_prod] using
    slotTransform_phase slot (fun t => M (slot t)) q₀
      (fun (_ : Unit) (_ : Finset (Fin k)) (_ : Fin k → Fin 1) (_ : Unit) => slotLift slot q f)
      () ∅ (fun _ => 0) () scale
      (fun r => simplexNode (M r) (q r (f r).2) (f r).1) (slotLift_node slot q M f)

theorem slotNode_phase (τ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (u : ℂ) (hu : τ ζ = Complex.exp u) (weight : (Fin k → Fin d) → ℤ)
    (hc : ∀ a, (slotTransform (fun t => M (slot t)) q₀ scale a).1 = (weight a : ℂ) * u)
    (f : R → JetIndex d J × G) :
    τ (ζ ^ (slotResidue slot q weight (fun r => (f r).2)).val) =
      Complex.exp (scale • (∑ b : Fin k → Fin d, (∏ r, ((slotPattern slot (fun _ => id) b r).map
        (simplexNode (M r) (q r (f r).2) (f r).1)).getD 1) • q₀ b)).1 := by
  rw [slotNode_symbol, slotResidue_phase slot q τ ζ hζ u hu weight f]
  simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, hc, Finset.sum_mul, mul_assoc]

end Q484.Smooth
