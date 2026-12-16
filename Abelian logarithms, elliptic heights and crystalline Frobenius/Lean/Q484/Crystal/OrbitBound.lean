import Q484.Crystal.PureOrbit
import Q484.Crystal.TensorLift

namespace Q484.Crystal

abbrev FrameTensor (ι κ : Type*) (k : ℕ) := (Fin k → Col ι κ) → ℂ

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Lines 3094–3128. A uniform finite test on the pure intersection
controls the approximation for every determinant-one parameter. The
initial point, subspace, minor section and both mark actions are allowed
to vary after the test set has been fixed. -/
theorem frame_orbit_bound (ι κ : Type*) [Fintype (Col ι κ)] (k : ℕ) :
    ∃ s : Finset (Fin 5 → ℤ), ∀ (W : Submodule ℂ (FrameTensor ι κ k))
      (P : FrameTensor ι κ k →L[ℂ] H) (R : H →L[ℂ] FrameTensor ι κ k)
      (L G : FrameTensor ι κ k →L[ℂ] FrameTensor ι κ k)
      (x v : FrameTensor ι κ k) (U V B : Matrix (Fin 2) (Fin 2) ℂ)
      (m : MarkIndex ι κ → ℂ),
      (∀ b ∈ s, ∀ y ∈ W ⊓ LinearMap.ker P.toLinearMap,
        tensorOp k (shearColMatrix (fun i => (b i : ℂ))) y ∈ W ⊓ LinearMap.ker P.toLinearMap) →
      (∀ y ∈ W, R (P y) ∈ W ∧ P (R (P y)) = P y) →
      (∀ y ∈ W, L y ∈ W) → (∀ y ∈ W, G y ∈ W) →
      V.det = U.det → U.det ≠ 0 → B.det = 1 →
      L x = tensorPower k (unmarkedColumns U V) → P (L x) = 0 →
      G (tensorPower k (rawFrame V B 0)) = tensorPower k (rawFrame V B m) → v ∈ W →
      ∃ w ∈ W, ‖tensorPower k (rawFrame V B m) - w‖ ≤
        ‖G‖ * (‖tensorCLM k (pureColMatrix (ι := ι) (κ := κ) (V * B * U⁻¹))‖ *
          ((1 + ‖R‖ * ‖P‖) * (‖L‖ * ‖x-v‖))) := by
  obtain ⟨s, hs⟩ := fixed_pure_tests ι κ k
  refine ⟨s, ?_⟩
  intro W P R L G x v U V B m tests hR hL hG he hu hb rem hx restore hv
  have hD := hs _ tests U V B he hu hb
  obtain ⟨w, hw, hbound⟩ := separate_pure W P R hR L
    (tensorCLM k (pureColMatrix (V * B * U⁻¹))) G hL hD hG hx hv
  rw [rem, tensorCLM_apply, tensorOp_power, transport_unmarked U V B he hu hb, restore] at hbound
  exact ⟨w, hw, hbound⟩

end Q484.Crystal
