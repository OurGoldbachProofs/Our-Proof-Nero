import Q484.Crystal.Budget
import Q484.Crystal.Hyperplane

namespace Q484.Crystal
open MvPolynomial Q484.Readout Q484.Criterion

variable {ι κ I K H : Type} [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
  [Field K] [CharZero K] [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem frame_criterion (ι κ I K H : Type) [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
    [Field K] [CharZero K] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (r : ℕ) (hr : p.totalDegree ≤ r)
    : ∃ s : Finset (Fin 5 → ℤ), ∀
    (Bp : Matrix (Fin 2) (Fin 2) K) (mp : MarkIndex ι κ → K) (hBp : Bp.det = 1)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (z : I → Fin 5 → ℂ) (m : I → MarkIndex ι κ → ℂ)
    (a : I) (d : I → ℂ) (δ : ℝ)
    (W : Submodule ℂ (FrameTensor ι κ (2*r)))
    (V : Matrix (Fin 2) (Fin 2) ℂ)
    (P : FrameTensor ι κ (2*r) →L[ℂ] H) (R : H →L[ℂ] FrameTensor ι κ (2*r))
    (L : FrameTensor ι κ (2*r) →L[ℂ] FrameTensor ι κ (2*r))
    (G : I → FrameTensor ι κ (2*r) →L[ℂ] FrameTensor ι κ (2*r))
    (x v : FrameTensor ι κ (2*r)) (D : I → ℝ)
    (tests : ∀ b ∈ s, ∀ y ∈ W ⊓ LinearMap.ker P.toLinearMap,
      tensorOp (2*r) (shearColMatrix (fun i => (b i : ℂ))) y ∈ W ⊓ LinearMap.ker P.toLinearMap)
    (hR : ∀ y ∈ W, R (P y) ∈ W ∧ P (R (P y)) = P y)
    (hL : ∀ y ∈ W, L y ∈ W) (hG : ∀ i, ∀ y ∈ W, G i y ∈ W)
    (he : U.det = V.det) (hv : V.det ≠ 0)
    (rem : L x = tensorPower (2*r) (unmarkedColumns V U)) (hx : P (L x) = 0)
    (restore : ∀ i, G i (tensorPower (2*r) (rawFrame U (fiveShears (z i)) 0)) =
      tensorPower (2*r) (rawFrame U (fiveShears (z i)) (m i))) (hw : v ∈ W)
    (err : ∀ i, ‖G i‖ * (‖tensorCLM (2*r) (pureColMatrix (ι := ι) (κ := κ)
      (U * fiveShears (z i) * V⁻¹))‖ * ((1 + ‖R‖ * ‖P‖) * (‖L‖ * ‖x-v‖))) ≤ D i)
    (Z : I → FrameTensor ι κ (2*r))
    (hz : ∀ i, Z i = tensorPower (2*r) (rawFrame U (fiveShears (z i)) (m i)))
    (f : I → ℂ) (hf : ∀ i, f i = aeval (markedEntries (m i) (fiveShears (z i))) p)
    (ha : f a ≠ 0)
    (bounds : let φ := frameForm (frameCoeff p r hr);
      ‖φ‖ * D a < ‖φ (Z a)‖ / 2 ∧
      ∀ i, (1 + ‖φ‖ / (‖φ (Z a)‖ / 2) * (‖Z a‖ + D a)) *
        (‖d i‖ * (D i + ‖f i / f a‖ * D a)) ≤ δ)
    (exclude : let c := frameCoeff p r hr;
      rationalFunctional K c (pureCoordinates _ (rawFrame 1 Bp mp)) = 0 →
      W ⊓ LinearMap.ker (frameForm c).toLinearMap < W →
      (∀ i, ∃ y ∈ W ⊓ LinearMap.ker (frameForm c).toLinearMap,
        ‖transformedSample d f Z a i - y‖ ≤ δ) → False),
    aeval (markedEntries mp Bp) p ≠ 0 := by
  obtain ⟨s, hs⟩ := frame_orbit_bound (H := H) ι κ (2*r)
  refine ⟨s, ?_⟩
  intro Bp mp hBp U z m a d δ W V P R L G x v D tests hR hL hG he hv rem hx restore hw err Z hz f hf ha bounds exclude
  have approx (i : I) : ∃ y ∈ W, ‖Z i - y‖ ≤ D i := by
    obtain ⟨y, hy, hy'⟩ := hs W P R L (G i) x v V U (fiveShears (z i)) (m i)
      tests hR hL (hG i) he hv (fiveShears_det _) rem hx (restore i) hw
    exact ⟨y, hy, by rw [hz]; exact hy'.trans (err i)⟩
  choose Y hY hD using approx
  exact frame_nonvanishing p r hr Bp mp hBp U z m a d δ W Y hY Z hz f hf ha
    (hyperplane_budget _ d f Z Y a D δ hD bounds.1 bounds.2) exclude

end Q484.Crystal
