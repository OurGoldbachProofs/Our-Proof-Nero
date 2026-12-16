import Q484.Main.Near
import Q484.Quant.Trace

namespace Q484.Quant
open Q484.Main Q484.Readout Q484.Criterion MvPolynomial

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

/-- A single quantitative comparison. The local divisibility is required
unconditionally at the selected entry, even when fp is nonzero. -/
theorem quantitative_grid {k n m exponent count : ℕ} {τ : ℂ} (hτ : τ ≠ 0)
    (U : Matrix ι ι ℂ) (b : ι → ℂ) (f : MvPolynomial ι ℚ)
    (a : ι → ℤ) (fp : K) (Φ : PowerSpace ι k →L[ℂ] ℂ) (c : ℂ)
    (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (read : ∀ z, Φ (sample k τ U z) = c * aeval z f)
    (W : Submodule ℂ (PowerSpace ι k))
    (stable : ∀ u : ι → ℂ, ∀ x ∈ W, tensorShear k u x ∈ W)
    (hn : 32 ≤ n) (hnm : n ≤ m) (hm : m ≤ 2*n) (he : exponent ≤ n)
    (close : Metric.infDist (sample k τ U b) (W : Set _) ≤ ((2:ℝ)^(n^5))⁻¹)
    (nodes : Fin count → ι → ℂ) (d : Option (Fin count) → ℂ)
    (hΦ : ‖Φ‖ ≤ (m:ℝ)^exponent)
    (hz : ‖sample k τ U (fun i => (a i : ℂ))‖ ≤ (m:ℝ)^exponent)
    (hmain : 1 ≤ ‖Φ (sample k τ U (fun i => (a i : ℂ)))‖ / 2 * (m:ℝ)^exponent)
    (hd : ∀ i, ‖d i‖ ≤ (m:ℝ)^exponent)
    (hg : ∀ i : Option (Fin count),
      ‖translate k τ U b (Option.elim i (fun j => (a j : ℂ)) nodes)‖ ≤ (m:ℝ)^exponent ∧
      ‖aeval (Option.elim i (fun j => (a j : ℂ)) nodes) f /
        aeval (fun j => (a j : ℂ)) f‖ ≤ (m:ℝ)^exponent)
    (T : TraceData fp W Φ d
      (fun i => aeval (Option.elim i (fun j => (a j : ℂ)) nodes) f)
      (fun i => sample k τ U (Option.elim i (fun j => (a j : ℂ)) nodes)) none
      ((2:ℝ)^(m^4))⁻¹)
    (congruent : TraceCongruences T) : False := by
  obtain ⟨v,hv,hsmall,hprec⟩ := near_space W _ hn hnm hm he close
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  exact grid_nonzero hτ ha read (assembleLevel τ U b f a (0 : K) Φ count nodes d
    W stable v hv _ _ (one_le_pow₀ h1) hsmall hprec hΦ hz hmain hd
    (fun i => (hg i).1) (fun i => (hg i).2) (traceAtZero T congruent)) rfl

end Q484.Quant
