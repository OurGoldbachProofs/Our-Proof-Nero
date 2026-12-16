import Q484.Arch.TraceBasis
import Q484.Arch.TracePolynomial
import Q484.Arch.Polydisc

namespace Q484.Arch

open MvPolynomial

variable {σ ι K L : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι]
  [Field K] [Field L] [Algebra K L] [Module.Finite K L] [Algebra.IsSeparable K L]
  [Algebra (MvPolynomial σ ℂ) K] [IsFractionRing (MvPolynomial σ ℂ) K]
  [Algebra (MvPolynomial σ ℂ) L] [IsScalarTower (MvPolynomial σ ℂ) K L]

/-- A single discriminant works simultaneously for all integral sections.
The degree and the numerical estimate on the trace are separate inputs,
coming from the projective chart at infinity and the compact preimage
of the unit polydisc respectively. -/
theorem fixedTrace_chart (b : Module.Basis ι K L)
    (hb : ∀ i, IsIntegral (MvPolynomial σ ℂ) (b i)) :
    ∃ A : Matrix ι ι (MvPolynomial σ ℂ), A.det ≠ 0 ∧
      ∀ x : L, IsIntegral (MvPolynomial σ ℂ) x →
        ∃ v : ι → MvPolynomial σ ℂ,
        (∀ i, algebraMap (MvPolynomial σ ℂ) K (v i) = Algebra.trace K L (b i * x)) ∧
        (∑ i, ((algebraMap (MvPolynomial σ ℂ) K A.det)⁻¹ *
          algebraMap (MvPolynomial σ ℂ) K (traceNumerator A v i)) • b i) = x ∧
        ∀ (D : ℕ) (B : ℝ), 0 ≤ B → (∀ j, (v j).totalDegree ≤ D) →
          (∀ j (z : σ → ℂ), (∀ i, ‖z i‖ = 1) → ‖eval z (v j)‖ ≤ B) →
          ∀ i, (traceNumerator A v i).totalDegree ≤
            (Finset.univ.sup fun j => (A.adjugate i j).totalDegree) + D ∧
          ∀ k, ‖(traceNumerator A v i).coeff k‖ ≤
            (∑ j, ∑ e ∈ (A.adjugate i j).support, ‖(A.adjugate i j).coeff e‖) * B := by
  classical
  obtain ⟨A, _, hA, _, hdet, _⟩ := traceBasis_regular b 0 (MvPolynomial σ ℂ) hb
    (isIntegral_zero)
  refine ⟨A, hdet, ?_⟩
  intro x hx
  obtain ⟨_, v, _, hv, _, _⟩ := traceBasis_regular b x (MvPolynomial σ ℂ) hb hx
  refine ⟨v, hv, (traceBasis_recover_map b x _ A v hA hv).2, ?_⟩
  intro D B hB hd hs i
  exact ⟨traceNumerator_totalDegree A v i hd,
    traceNumerator_coeff A v i hB (fun j k => polydisc_coeff_le _ k (hs j))⟩

end Q484.Arch
