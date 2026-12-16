import Q484.Crystal.FrameFunctional
import Q484.Crystal.OrbitBound
import Q484.Criterion.OneEquation

namespace Q484.Crystal

open MvPolynomial Q484.Readout Q484.Criterion

variable {ι κ I K : Type} [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
  [Field K] [CharZero K]

noncomputable def frameForm {k : ℕ} (c : (Fin k → Col ι κ) → ℚ) :
    FrameTensor ι κ k →L[ℂ] ℂ :=
  (rationalFunctional ℂ c).toContinuousLinearMap

noncomputable def frameCoeff
    (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (r : ℕ) (hr : p.totalDegree ≤ r) : (Fin (2*r) → Col ι κ) → ℚ :=
  Classical.choose (frame_functional p r hr)

/-- At the last stopping step the proper subspace is produced here, not
required from the comparison. The input exclude is the remaining
comparison contradiction for corrected samples in a proper subspace. -/
theorem frame_nonvanishing
    (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (r : ℕ) (hr : p.totalDegree ≤ r)
    (Bp : Matrix (Fin 2) (Fin 2) K) (mp : MarkIndex ι κ → K) (hBp : Bp.det = 1)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (z : I → Fin 5 → ℂ) (m : I → MarkIndex ι κ → ℂ)
    (a : I) (d : I → ℂ) (δ : ℝ)
    (W : Submodule ℂ (FrameTensor ι κ (2*r)))
    (Y : I → FrameTensor ι κ (2*r)) (hY : ∀ i, Y i ∈ W)
    (Z : I → FrameTensor ι κ (2*r))
    (hz : ∀ i, Z i = tensorPower (2*r) (rawFrame U (fiveShears (z i)) (m i)))
    (f : I → ℂ) (hf : ∀ i, f i = aeval (markedEntries (m i) (fiveShears (z i))) p)
    (ha : f a ≠ 0)
    (bounds : let c := frameCoeff p r hr
      ‖frameForm c‖ * ‖Z a - Y a‖ < ‖frameForm c (Z a)‖ / 2 ∧
      ∀ i, (1 + ‖frameForm c‖ / ‖frameForm c (Y a)‖ * ‖Y a‖) *
        (‖d i‖ * (‖Z i - Y i‖ + ‖f i / f a‖ * ‖Z a - Y a‖)) ≤ δ)
    (exclude : let c := frameCoeff p r hr
      rationalFunctional K c (pureCoordinates _ (rawFrame 1 Bp mp)) = 0 →
      W ⊓ LinearMap.ker (frameForm c).toLinearMap < W →
      (∀ i, ∃ y ∈ W ⊓ LinearMap.ker (frameForm c).toLinearMap,
        ‖transformedSample d f Z a i - y‖ ≤ δ) → False) :
    aeval (markedEntries mp Bp) p ≠ 0 := by
  let c := frameCoeff p r hr
  have hc := Classical.choose_spec (frame_functional p r hr)
  have read (i : I) : frameForm c (Z i) = U.det ^ r * f i := by
    rw [hz, hf]
    exact hc ℂ U _ (m i) (fiveShears_det _)
  obtain ⟨anchor, budget⟩ := bounds
  apply Q484.Criterion.nonvanishing _ W (frameForm c) d f Z Y a _ δ ha read hY anchor budget
  intro h
  exact exclude (by unfold frameCoeff; rw [hc K _ _ _ hBp, h, mul_zero])

end Q484.Crystal
