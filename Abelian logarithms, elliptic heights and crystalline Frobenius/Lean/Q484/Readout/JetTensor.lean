import Q484.Readout.JetPolynomial
import Q484.Readout.Functional
import Q484.Criterion.Adjugate

namespace Q484.Readout
open MvPolynomial Matrix

variable {ι : Type} [DecidableEq ι] [Fintype ι]

noncomputable def jetTensor (k : ℕ) (a : ι → ℚ) (e : Unit ⊕ ι ⊕ (ι × ι) → ℚ)
    (f : MvPolynomial ι ℚ) (w : Fin k → Unit ⊕ ι ⊕ (ι × ι)) : MvPolynomial ι ℚ :=
  (∏ i, C (e (w i))) - (f * C ((aeval a f)⁻¹)) *
    ∏ i, ((jetPolynomial ι).adjugate *ᵥ
      (fun j => C ((jetMatrix a *ᵥ e) j))) (w i)

private theorem jet_cast_eval {K : Type} [Field K] [CharZero K]
    (a : ι → ℚ) (f : MvPolynomial ι ℚ) :
    algebraMap ℚ K (aeval a f) = aeval (fun i => (a i : K)) f := by
  have h : (Algebra.ofId ℚ K).comp (aeval a) = aeval (fun i => (a i : K)) := by
    ext i
    simp
  exact DFunLike.congr_fun h f

theorem aeval_jetTensor {K : Type} [Field K] [CharZero K]
    (k : ℕ) (a : ι → ℚ) (e : Unit ⊕ ι ⊕ (ι × ι) → ℚ)
    (f : MvPolynomial ι ℚ) (z : ι → K) (w : Fin k → Unit ⊕ ι ⊕ (ι × ι)) :
    aeval z (jetTensor k a e f w) =
      Q484.Criterion.polyH k (pureCoordinates k) (jetMatrix z)
        (jetMatrix (fun i => (a i : K))) (fun j => (e j : K))
        (aeval z f) (aeval (fun i => (a i : K)) f) w := by
  have hadj : (jetPolynomial ι).adjugate.map (aeval z) = (jetMatrix z).adjugate := by
    exact ((aeval z : MvPolynomial ι ℚ →ₐ[ℚ] K).map_adjugate (jetPolynomial ι)).trans (congrArg Matrix.adjugate (jetPolynomial_map z))
  have ha : (jetMatrix a).map (algebraMap ℚ K) = jetMatrix (fun i => (a i : K)) := by
    rw [← jetPolynomial_map a, ← jetPolynomial_map (fun i => (a i : K))]
    ext i j
    simp only [Matrix.map_apply, jet_cast_eval]
  unfold jetTensor Q484.Criterion.polyH
  rw [jetMatrix_det, one_pow, one_smul, ← hadj, ← ha]
  have he : (fun j => (e j : K)) = (fun j => algebraMap ℚ K (e j)) := by funext j; simp
  rw [he]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pureCoordinates, map_sub,
    map_prod, map_mul, aeval_C, map_inv₀, jet_cast_eval, div_eq_mul_inv,
    Matrix.mulVec, dotProduct, map_sum, Matrix.map_apply]

end Q484.Readout



