import Q484.Smooth.SlotNode
import Q484.Smooth.JointSampling

namespace Q484.Smooth
open Matrix
noncomputable section

variable {K R G σ : Type} [Field K] [Fintype R] [DecidableEq R] {k d N J : ℕ} [NeZero N]
    (slot : Fin k ↪ R) (q : R → G → Fin d → ZMod N)
    (M D : R → Matrix (Fin d) (Fin d) ℂ)
    (τ : K →+* ℂ) (u : ℂ) (weight : (Fin k → Fin d) → ℤ) (v : (Fin k → Fin d) → σ → K)

def slotCoefficients (b : Fin k → Fin d) : ℂ × (σ → ℂ) :=
  (((jointMatrix (fun t => D (slot t)))ᵀ *ᵥ (fun a => (weight a : ℂ) * u)) b, fun i => τ (v b i))

theorem slotCoefficients_scalar (hDM : ∀ r, D r * M r = 1) (a : Fin k → Fin d) :
    (slotTransform (fun t => M (slot t)) (slotCoefficients slot D τ u weight v) 1 a).1 =
      (weight a : ℂ) * u := by
  simp only [slotTransform, one_smul, Prod.fst_sum, Prod.smul_fst, smul_eq_mul]
  change ((jointMatrix (fun t => M (slot t)))ᵀ *ᵥ
    ((jointMatrix (fun t => D (slot t)))ᵀ *ᵥ (fun a => (weight a : ℂ) * u))) a = _
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, jointMatrix_mul _ _ (fun t => hDM (slot t)),
    Matrix.transpose_one, Matrix.one_mulVec]

theorem slotCoefficients_phase (hDM : ∀ r, D r * M r = 1)
    (ζ : K) (hζ : ζ ^ N = 1) (hu : τ ζ = Complex.exp u)
    (f : R → JetIndex d J × G) :
    τ (ζ ^ (slotResidue slot q weight (fun r => (f r).2)).val) =
      Complex.exp ((1 : ℂ) • (∑ b : Fin k → Fin d, (∏ r, ((slotPattern slot (fun _ => id) b r).map
        (simplexNode (M r) (q r (f r).2) (f r).1)).getD 1) • slotCoefficients slot D τ u weight v b)).1 :=
  slotNode_phase slot q M _ 1 τ ζ hζ u hu weight
    (slotCoefficients_scalar slot M D τ u weight v hDM) f

end
end Q484.Smooth
