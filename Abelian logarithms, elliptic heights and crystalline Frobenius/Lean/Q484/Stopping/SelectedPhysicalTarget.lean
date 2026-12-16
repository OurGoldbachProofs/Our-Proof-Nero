import Q484.Stopping.SelectedCoefficients
import Q484.Stopping.TargetSample

namespace Q484.Stopping
open Q484.Main Q484.Readout Q484.Smooth Q484.Scales Filter
open scoped Classical

set_option maxHeartbeats 2500000 in
theorem selected_physical_target {n d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
    {k p b c : ℕ} {j q : ℕ → ℕ} (hb : 0 < b)
    (hs : ∀ᶠ r in atTop, SelectedAt k (2 * Real.pi * Complex.I)
      (scaledPeriod period t (2 * Real.pi * Complex.I)) (t mark) p b c r (j r) (q r))
    (a : ℝ) :
    ∀ᶠ r in atTop,
      let τ := 2 * Real.pi * Complex.I
      let F := stageSystem k τ (scaledPeriod period t τ) (t mark) c (level b c) (cutoff b) r (j r)
      let P := primeWindowSet (window b r (j r))
      let m := sampledIndex F P (q r)
      let D := degree b r (j r)
      ∀ {w : ℕ} (A : Matrix (Fin k → Letter (Fin n)) (Fin w) ℤ)
        (B : Matrix (Fin w) (Fin k → Letter (Fin n)) ℤ),
      w ≤ c → B * A = 1 → (∀ i y, |A y i| ≤ (2:ℤ)^Scales.count b r (j r)) →
      equationSpace ℚ F = Submodule.span ℚ (Set.range fun i => fun y => (A y i : ℚ)) →
      ∃ u : Fin w → ℂ, (∀ i, ‖u i‖ ≤ (2:ℝ)^(m^2)) ∧
        ∀ g, ‖globalFullTransform (fun _ : Fin k => shiftBasisMatrix h period t mark)
          (pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter h)) g -
          ∑ i, ((A.submatrix (targetWord k h) id) g i : ℂ) * u i‖ ≤
            (2:ℝ)^(-4 * precision a m D) / 2 := by
  filter_upwards [selected_coefficients hb hs a] with r hr
  intro τ F P m D w A B hw hBA hA hQ
  obtain ⟨u,hsize,herr⟩ := hr A B hw hBA hA hQ
  refine ⟨u,hsize,fun g => ?_⟩
  rw [target_sample]
  exact herr (targetWord k h g)

end Q484.Stopping
