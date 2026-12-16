import Q484.Quant.Input
import Q484.Quant.UniformGrid

namespace Q484.Quant
open Filter Q484.Main Q484.Readout Q484.Stopping Q484.Criterion MvPolynomial

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
  {r u : ℕ} {E : ℝ} {z : ι → K}

noncomputable def QuantitativeInput.form (x : QuantitativeInput r u E z) (j : ℕ) :=
  (integralForm ℂ (x.c j)).toContinuousLinearMap

theorem QuantitativeInput.exclusion (x : QuantitativeInput r u E z)
    {τ : ℂ} (hτ : τ ≠ 0) (U : Matrix ι ι ℂ) (hu : U.det ≠ 0)
    (b : ι → ℂ) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2*n →
    ∀ j, coeffHeight (x.f j) ≤ (m:ℝ)^D →
    ∀ W : Submodule ℂ (PowerSpace ι (Fintype.card ι * r)),
    (∀ v : ι → ℂ, ∀ y ∈ W, tensorShear (Fintype.card ι * r) v y ∈ W) →
    Metric.infDist (sample (Fintype.card ι * r) τ U b) (W : Set _) ≤ ((2:ℝ)^(n^5))⁻¹ →
    ∀ (count : ℕ) (nodes : Fin count → ι → ℂ) (d : Option (Fin count) → ℂ),
    (∀ i, ‖nodes i‖ ≤ (m:ℝ)^D) → (∀ i, ‖d i‖ ≤ (m:ℝ)^D) →
    ∀ (T : TraceData (aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (x.f j))) W (x.form j) d
      (fun i => aeval (Option.elim i (fun t => (x.a j t : ℂ)) nodes)
        (MvPolynomial.map (algebraMap ℤ ℚ) (x.f j)))
      (fun i => sample (Fintype.card ι * r) τ U (Option.elim i (fun t => (x.a j t : ℂ)) nodes)) none
      ((2:ℝ)^(m^4))⁻¹), ¬ TraceCongruences T := by
  have hc : (x.D : ℂ) * U.det ^ r ≠ 0 :=
    mul_ne_zero (by exact_mod_cast x.hD.ne') (pow_ne_zero _ hu)
  filter_upwards [uniform_grid (K := K) hτ U b (Fintype.card ι * r) r (D+1) x.anchors hc,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop x.B),
    eventually_ge_atTop 1] with n hg hB hn
  intro m hl hm j hH W hs hclose count nodes d hnodes hd T
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hn.trans hl
  have hpow := pow_le_pow_right₀ h1 (Nat.le_succ D)
  have hnorm : ‖x.form j‖ ≤ (m:ℝ)^(D+1) := by
    rw [pow_succ']
    exact (x.bound j).trans (mul_le_mul (hB.trans (Nat.cast_le.mpr hl)) hH
      (le_trans (by norm_num : (0:ℝ) ≤ 2) (coeffHeight_min _)) (by positivity))
  exact hg m hl hm (x.f j) (x.hf j).2
    (fun t => (coeffHeight_bound _ t).trans (hH.trans hpow))
    (x.a j) (x.ha j) (x.hne j) (x.form j) hnorm
    (x.read j ℂ τ U) W hs hclose count nodes d
    (fun i => (hnodes i).trans hpow) (fun i => (hd i).trans hpow) _ T

end Q484.Quant
