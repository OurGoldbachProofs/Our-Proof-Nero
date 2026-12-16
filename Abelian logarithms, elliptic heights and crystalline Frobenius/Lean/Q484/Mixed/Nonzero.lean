import Q484.Mixed.Period
import Q484.Main.SelectedGrid
import Q484.Main.Level

namespace Q484.Mixed

open Q484.Main Q484.Readout Q484.Criterion Q484.Scales Q484.Stopping Filter Module MvPolynomial

theorem mixed_det_unit {I T : Type} [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T]
    {τ : ℂ} (hτ : τ ≠ 0) (Ω Ψ : Matrix I I ℂ) (h : Ω * Ψ = 1) :
    IsUnit (τ • period (T := T) Ψ τ⁻¹).det := by
  have inv := period_mul (T := T) Ω Ψ τ τ⁻¹ h (mul_inv_cancel₀ hτ)
  have hd := congrArg Matrix.det inv
  rw [Matrix.det_mul, Matrix.det_one] at hd
  have hu : IsUnit ((period (T := T) Ω τ).det * (period (T := T) Ψ τ⁻¹).det) := by
    rw [hd]
    exact isUnit_one
  rw [Matrix.det_smul]
  exact ((isUnit_iff_ne_zero.mpr hτ).pow _).mul
    (isUnit_of_mul_isUnit_right hu)

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Field K]

theorem selected_nonzero {k : ℕ} {τ : ℂ} (hτ : τ ≠ 0) {U : Matrix ι ι ℂ}
    (hU : IsUnit U.det) (v : ι → ℂ) (f : MvPolynomial ι ℚ) (a : ι → ℤ)
    (fp : K) (Φ : PowerSpace ι (k+1) →L[ℂ] ℂ)
    (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (r : ℕ) (read : ∀ z, Φ (sample (k+1) τ U z) = U.det ^ r * aeval z f) (D : ℕ)
    {p b d : ℕ} {j q : ℕ → ℕ}
    (hN : Tendsto (fun n => stageSize d (level b d n) (j n)) atTop atTop)
    (h : ∀ᶠ n in atTop, SelectedAt (k+1) τ U v p b d n (j n) (q n)) :
    let F := fun n => stageSystem (k+1) τ U v d (level b d) (cutoff b) n (j n)
    let P := fun n => primeWindowSet (window b n (j n))
    let W := fun n => equationSpace ℂ (F n)
    (∀ᶠ n in atTop, ∀ z ∈ W n, ∀ x : ι → ℂ, tensorShear (k+1) x z ∈ W n) →
    (∀ᶠ n in atTop, 2 ≤ finrank ℂ (W n) →
      let m := sampledIndex (F n) (P n) (q n)
      ∃ (count : ℕ) (nodes : Fin count → ι → ℂ) (c : Option (Fin count) → ℂ),
      (∀ i, ‖nodes i‖ ≤ (m:ℝ)^D) ∧ (∀ i, ‖c i‖ ≤ (m:ℝ)^D) ∧
      Nonempty (TraceData fp (W n) Φ c
        (fun i => aeval (Option.elim i (fun l => (a l : ℂ)) nodes) f)
        (fun i => sample (k+1) τ U (Option.elim i (fun l => (a l : ℂ)) nodes)) none
        ((2:ℝ)^(m^4))⁻¹)) → fp ≠ 0 := by
  intro F P W stable trace
  have hne : Φ (sample (k+1) τ U (fun i => (a i : ℂ))) ≠ 0 := by
    rw [read]
    exact mul_ne_zero (pow_ne_zero r hU.ne_zero) ha
  obtain ⟨levelData⟩ := selected_grid hτ hU v f a fp Φ hne D hN h stable trace
  exact grid_nonzero hτ ha read levelData

end Q484.Mixed

