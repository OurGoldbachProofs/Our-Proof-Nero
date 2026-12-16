import Q484.Projection.Growth
import Q484.Projection.Fibre
import Q484.Projection.DegreeGrowth

namespace Q484.Projection
open MvPolynomial Q484.PositiveSection Module
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {F B I J σ K L : Type} [Field F] [Algebra F ℂ]
    [Fintype I] [Fintype J] [Fintype σ] [CommRing B] [Algebra F B]
    [Algebra (MvPolynomial σ F) B] [IsScalarTower F (MvPolynomial σ F) B]
    [Module.Finite (MvPolynomial σ F) B]
    [Field K] [Field L] [Algebra (MvPolynomial σ F) K] [IsFractionRing (MvPolynomial σ F) K]
    [Algebra B L] [Algebra K L] [Algebra (MvPolynomial σ F) L]
    [IsScalarTower (MvPolynomial σ F) K L] [IsScalarTower (MvPolynomial σ F) B L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- Growth on all polydiscs simultaneously bounds the degree and the
coefficient size, even for a nonlinear affine Noether normalization. -/
theorem trace_growth (z : I → B) (M : ℕ) (s : J → B) (c : J → ℂ)
    {H : ℝ} (hH : 0 ≤ H)
    (hs : ∀ φ : B →ₐ[F] ℂ, ‖(∑ j, c j * φ (s j)) * frame z φ ^ M‖ ≤ H)
    (b : B) (v : J → MvPolynomial σ F)
    (hv : ∀ j, algebraMap (MvPolynomial σ F) K (v j) =
      Algebra.trace K L (algebraMap B L (b * s j)))
    (T : ℝ) (hT : 1 ≤ T) (d : ℕ)
    (hg : ∀ r : ℝ, 1 ≤ r → ∀ φ : B →ₐ[F] ℂ,
      (∀ i, ‖φ (algebraMap (MvPolynomial σ F) B (X i))‖ ≤ r) →
        (∀ i, ‖φ (z i)‖ ≤ T * r ^ d) ∧ ‖φ b‖ ≤ T * r ^ d) :
    let p := ∑ j, C (c j) * MvPolynomial.map (algebraMap F ℂ) (v j)
    p.totalDegree ≤ d * (M+1) ∧
      ∀ t : σ → ℂ, (∀ i, ‖t i‖ = 1) →
        ‖eval t p‖ ≤ (finrank K L : ℝ) * (T * (H * (1 + Fintype.card I * T)^M)) := by
  intro p
  have bound (r : ℝ) (hr : 1 ≤ r) (t : σ → ℂ) (ht : ∀ i, ‖t i‖ = r) :
      ‖eval t p‖ ≤ (finrank K L : ℝ) * (T * (H * (1 + Fintype.card I * T)^M)) *
        r ^ (d * (M+1)) := by
    have hb := fibre_trace_bound_sum (fun j => b * s j) c v hv r
      (T * (H * (1 + Fintype.card I * T)^M) * r^(d * (M+1)))
      (fun φ hφ => bounded_product z M s c hH hs b φ hT hr d (hg r hr φ hφ).1
        (hg r hr φ hφ).2) t (fun i => (ht i).le)
    rw [← mul_assoc] at hb
    simpa only [p, map_sum, map_mul, eval_C, eval_map] using hb
  refine ⟨totalDegree_le_of_growth p _ _ bound, fun t ht => ?_⟩
  simpa only [one_pow, mul_one] using bound 1 le_rfl t ht

end Q484.Projection
