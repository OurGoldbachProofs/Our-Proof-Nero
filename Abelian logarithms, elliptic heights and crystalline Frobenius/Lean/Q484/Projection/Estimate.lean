import Q484.Projection.TraceFamily
import Q484.Projection.LocalizedSum
import Q484.Projection.CompactGrowth
import Q484.Projection.Regular

namespace Q484.Projection
open MvPolynomial Q484.PositiveSection Q484.Arch Module
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {F B I ι σ K L : Type} [Field F] [Algebra F ℂ]
    [Fintype I] [Fintype ι] [DecidableEq ι] [Fintype σ] [CommRing B] [IsDomain B]
    [Algebra F B] [Algebra (MvPolynomial σ F) B] [IsScalarTower F (MvPolynomial σ F) B]
    [Module.Finite (MvPolynomial σ F) B]
    [Field K] [Field L] [Algebra (MvPolynomial σ F) K] [IsFractionRing (MvPolynomial σ F) K]
    [Algebra B L] [IsFractionRing B L] [Algebra K L] [Algebra (MvPolynomial σ F) L]
    [IsScalarTower (MvPolynomial σ F) K L] [IsScalarTower (MvPolynomial σ F) B L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]

noncomputable def tracePoint (w : ι → B) (δ : B) (φ : B →ₐ[F] ℂ) :
    (σ ⊕ ι ⊕ Unit) → ℂ :=
  Sum.elim (fun i => φ (algebraMap (MvPolynomial σ F) B (X i)))
    (Sum.elim (fun i => φ (w i)) (fun _ => (φ δ)⁻¹))

theorem estimate_on_chart [IsIntegrallyClosed (MvPolynomial σ F)] (z : I → B) (b : Module.Basis ι K L) (w : ι → B)
    (hw : ∀ i, algebraMap B L (w i) = b i)
    (A : Matrix ι ι (MvPolynomial σ F))
    (hA : (algebraMap (MvPolynomial σ F) K).mapMatrix A = Algebra.traceMatrix K b) :
    ∃ (D d : ℕ) (P Q : ℝ), 0 ≤ P ∧ 1 ≤ Q ∧
      ∀ (J : Type) [Fintype J] (M : ℕ) (s : J → B) (c : J → ℂ) (H : ℝ), 0 ≤ H →
      (∀ φ : B →ₐ[F] ℂ, ‖(∑ j, c j * φ (s j)) * frame z φ ^ M‖ ≤ H) →
      ∃ p : MvPolynomial (σ ⊕ ι ⊕ Unit) ℂ,
        p.totalDegree ≤ D + d * (M+1) + 1 + 1 ∧
        (∀ t, (∀ i, ‖t i‖ = 1) → ‖eval t p‖ ≤ P * (H * Q^M)) ∧
        (∀ k, ‖p.coeff k‖ ≤ P * (H * Q^M)) ∧
        ∀ φ : B →ₐ[F] ℂ, φ (algebraMap (MvPolynomial σ F) B A.det) ≠ 0 →
          eval (tracePoint (σ := σ) w (algebraMap (MvPolynomial σ F) B A.det) φ) p =
            ∑ j, c j * φ (s j) := by
  classical
  obtain ⟨T, hT, d, hg⟩ := polynomialGrowth (F := F) (σ := σ) B (Sum.elim z w)
  let A' := (MvPolynomial.map (algebraMap F ℂ)).mapMatrix A
  let D := Finset.univ.sup fun i => Finset.univ.sup fun j => (A'.adjugate i j).totalDegree
  let S := ∑ i, ∑ j, ∑ e ∈ (A'.adjugate i j).support, ‖(A'.adjugate i j).coeff e‖
  have hT' : 0 ≤ T := zero_le_one.trans hT
  let Q := 1 + (Fintype.card I : ℝ) * T
  have hQ : 1 ≤ Q := le_add_of_nonneg_right (by positivity)
  have hS : 0 ≤ S := by unfold S; positivity
  refine ⟨D, d, S * ((finrank K L : ℝ) * T), Q, by positivity, hQ, ?_⟩
  intro J _ M s c H hH hs
  obtain ⟨v, hv, hu⟩ := bounded_trace_family (σ := σ) z b w hw T hT d hg M s c hH hs
  let u := fun i => ∑ j, C (c j) * MvPolynomial.map (algebraMap F ℂ) (v j i)
  have hP (t : (σ ⊕ ι ⊕ Unit) → ℂ) (ht : ∀ i, ‖t i‖ = 1) :
      ‖eval t (traceChart A' u)‖ ≤ S * ((finrank K L : ℝ) * T) * (H * Q^M) := by
    simpa only [S, mul_assoc] using traceChart_bound A' u (fun i => (hu i).2) t ht
  exact ⟨traceChart A' u, traceChart_degree A' u (fun i => (hu i).1), hP,
    fun k => polydisc_coeff_le _ k hP, localized_trace_sum b w hw s c A v hA hv⟩

end Q484.Projection


