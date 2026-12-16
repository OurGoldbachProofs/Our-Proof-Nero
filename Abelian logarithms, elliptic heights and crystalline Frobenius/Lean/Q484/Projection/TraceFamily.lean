import Q484.Projection.TraceGrowth


import Q484.Projection.Regular

namespace Q484.Projection
open MvPolynomial Q484.PositiveSection Module
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {F B I ι σ K L : Type} [Field F] [Algebra F ℂ]
    [Fintype I] [Fintype ι] [DecidableEq ι] [Fintype σ] [CommRing B] [IsDomain B]
    [Algebra F B] [Algebra (MvPolynomial σ F) B] [IsScalarTower F (MvPolynomial σ F) B]
    [Module.Finite (MvPolynomial σ F) B]
    [Field K] [Field L] [Algebra (MvPolynomial σ F) K] [IsFractionRing (MvPolynomial σ F) K]
    [Algebra B L] [IsFractionRing B L] [Algebra K L] [Algebra (MvPolynomial σ F) L]
    [IsScalarTower (MvPolynomial σ F) K L] [IsScalarTower (MvPolynomial σ F) B L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]

theorem bounded_trace_family [IsIntegrallyClosed (MvPolynomial σ F)]
    (z : I → B) (b : Module.Basis ι K L) (w : ι → B) (hw : ∀ i, algebraMap B L (w i) = b i)
    (T : ℝ) (hT : 1 ≤ T) (d : ℕ)
    (hg : ∀ r : ℝ, 1 ≤ r → ∀ φ : B →ₐ[F] ℂ,
      (∀ i, ‖φ (algebraMap (MvPolynomial σ F) B (X i))‖ ≤ r) →
        ∀ j, ‖φ (Sum.elim z w j)‖ ≤ T * r ^ d)
    {J : Type} [Fintype J] (M : ℕ) (s : J → B) (c : J → ℂ) {H : ℝ} (hH : 0 ≤ H)
    (hs : ∀ φ : B →ₐ[F] ℂ, ‖(∑ j, c j * φ (s j)) * frame z φ ^ M‖ ≤ H) :
    ∃ v : J → ι → MvPolynomial σ F,
      (∀ j i, algebraMap (MvPolynomial σ F) K (v j i) =
        Algebra.trace K L (b i * algebraMap B L (s j))) ∧
      ∀ i, let p := ∑ j, C (c j) * MvPolynomial.map (algebraMap F ℂ) (v j i)
           p.totalDegree ≤ d * (M+1) ∧ ∀ t : σ → ℂ, (∀ k, ‖t k‖ = 1) →
             ‖eval t p‖ ≤ (finrank K L : ℝ) * (T * (H * (1 + Fintype.card I * T)^M)) := by
  classical
  obtain ⟨_, _, _, h⟩ := regular_trace_data (R := MvPolynomial σ F) b w hw
  choose v hv using fun j => h (s j)
  refine ⟨v, hv, fun i => ?_⟩
  refine trace_growth (K := K) (L := L) z M s c hH hs (w i) (fun j => v j i) ?_ T hT d ?_
  · intro j
    rw [map_mul, hw, hv]
  · intro r hr φ hφ
    exact ⟨fun k => hg r hr φ hφ (Sum.inl k), hg r hr φ hφ (Sum.inr i)⟩

end Q484.Projection
