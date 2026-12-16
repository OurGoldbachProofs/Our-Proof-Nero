import Q484.Main.Level
import Q484.Main.Precision

namespace Q484.Main
open Q484.Readout Q484.Criterion MvPolynomial Matrix
noncomputable section
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

/-- Supply the two accuracy conditions from a common bound M and a
single approximation of the initial period tensor.  The losses are
independent of the number of samples and of the coefficient field. -/
def assembleLevel {k : ℕ} (τ : ℂ) (U : Matrix ι ι ℂ) (b : ι → ℂ)
    (f : MvPolynomial ι ℚ) (a : ι → ℤ) (fp : K) (Φ : PowerSpace ι k →L[ℂ] ℂ)
    (count : ℕ) (nodes : Fin count → ι → ℂ) (d : Option (Fin count) → ℂ)
    (W : Submodule ℂ (PowerSpace ι k))
    (stable : ∀ u : ι → ℂ, ∀ x ∈ W, tensorShear k u x ∈ W)
    (v : PowerSpace ι k) (hv : v ∈ W)
    (M radius : ℝ) (hM : 1 ≤ M)
    (hsmall : M ^ 3 * ‖sample k τ U b - v‖ < 1)
    (hprec : 6 * M ^ 6 * ‖sample k τ U b - v‖ ≤ radius)
    (hΦ : ‖Φ‖ ≤ M)
    (hz : ‖sample k τ U (fun i => (a i : ℂ))‖ ≤ M)
    (hmain : 1 ≤ ‖Φ (sample k τ U (fun i => (a i : ℂ)))‖ / 2 * M)
    (hd : ∀ i, ‖d i‖ ≤ M)
    (ht : ∀ i : Option (Fin count),
      ‖translate k τ U b (Option.elim i (fun j => (a j : ℂ)) nodes)‖ ≤ M)
    (hr : ∀ i : Option (Fin count),
      ‖aeval (Option.elim i (fun j => (a j : ℂ)) nodes) f /
        aeval (fun j => (a j : ℂ)) f‖ ≤ M)
    (traceData : TraceData fp W Φ d
      (fun i => aeval (Option.elim i (fun j => (a j : ℂ)) nodes) f)
      (fun i => sample k τ U (Option.elim i (fun j => (a j : ℂ)) nodes)) none radius) :
    GridLevel k τ U b f a fp Φ where
  count := count
  nodes := nodes
  d := d
  W := W
  stable := stable
  v := v
  hv := hv
  radius := radius
  traceData := traceData
  anchor := anchor_loss hM (norm_nonneg _) hmain (norm_nonneg _) hΦ (ht none) hsmall
  precision := by
    have hm : 0 < M := by linarith
    have ha : 0 < ‖Φ (sample k τ U (fun i => (a i : ℂ)))‖ / 2 :=
      pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hmain) hm.le
    have he : ‖sample k τ U b - v‖ ≤ 1 :=
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hM (n := 3))).trans hsmall.le
    intro z T Z h i
    exact (precision_loss hM (norm_nonneg _) he ha hmain (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (ht i) (ht none) hz hΦ (hr i) (hd i)).trans hprec

end
end Q484.Main
