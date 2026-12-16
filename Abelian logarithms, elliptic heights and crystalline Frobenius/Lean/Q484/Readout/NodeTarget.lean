import Q484.Stopping.TargetSample
namespace Q484.Readout
open Q484.Main Q484.Stopping Q484.Smooth

variable {n d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (z : Fin n → ℂ)

theorem nodeTarget (k : ℕ) (g : Fin k → Fin d) :
    globalFullTransform (fun _ : Fin k => shiftBasisMatrix h period t (t.symm z))
      (pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter h)) g =
    sample k (2*Real.pi*Complex.I) (scaledPeriod period t (2*Real.pi*Complex.I))
      z (targetWord k h g) := by
  rw [target_sample, LinearEquiv.apply_symm_apply]

theorem nodeTarget_approx {k w : ℕ} {ε : ℝ}
    (A : Matrix (Fin k → Letter (Fin n)) (Fin w) ℤ) (u : Fin w → ℂ)
    (ha : ∀ r, ‖sample k (2*Real.pi*Complex.I) (scaledPeriod period t (2*Real.pi*Complex.I))
      z r - ∑ j, (A r j : ℂ)*u j‖ ≤ ε) (g : Fin k → Fin d) :
    ‖globalFullTransform (fun _ : Fin k => shiftBasisMatrix h period t (t.symm z))
      (pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter h)) g -
        ∑ j, (A (targetWord k h g) j : ℂ)*u j‖ ≤ ε := by
  rw [nodeTarget]
  exact ha _

end Q484.Readout
