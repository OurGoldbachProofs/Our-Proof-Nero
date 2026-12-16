import Q484.Projection.LocalizedField

namespace Q484.Projection
open MvPolynomial Q484.Arch

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem trace_chart_eval_sum {ι σ J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (A : Matrix ι ι (MvPolynomial σ ℂ)) (v : J → ι → MvPolynomial σ ℂ)
    (c : J → ℂ) (z : (σ ⊕ ι ⊕ Unit) → ℂ) :
    eval z (traceChart A (fun i => ∑ j, C (c j) * v j i)) =
      ∑ j, c j * eval z (traceChart A (v j)) := by
  have hn (i : ι) : traceNumerator A (fun k => ∑ j, C (c j) * v j k) i =
      ∑ j, C (c j) * traceNumerator A (v j) i := by
    simp only [traceNumerator, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  simp only [traceChart_eval, hn, map_sum, map_mul, eval_C, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_assoc]

variable {ι σ J F B K L : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    [Field F] [Algebra F ℂ] [CommRing B] [IsDomain B] [Algebra F B]
    [Algebra (MvPolynomial σ F) B] [IsScalarTower F (MvPolynomial σ F) B]
    [Field K] [Field L] [Algebra K L] [Module.Finite K L] [Algebra.IsSeparable K L]
    [Algebra (MvPolynomial σ F) K] [Algebra B L] [IsFractionRing B L]
    [Algebra (MvPolynomial σ F) L] [IsScalarTower (MvPolynomial σ F) B L]
    [IsScalarTower (MvPolynomial σ F) K L]

theorem localized_trace_sum (b : Module.Basis ι K L) (basis : ι → B)
    (hb : ∀ i, algebraMap B L (basis i) = b i) (s : J → B) (c : J → ℂ)
    (A : Matrix ι ι (MvPolynomial σ F)) (v : J → ι → MvPolynomial σ F)
    (hA : (algebraMap (MvPolynomial σ F) K).mapMatrix A = Algebra.traceMatrix K b)
    (hv : ∀ j i, algebraMap (MvPolynomial σ F) K (v j i) =
      Algebra.trace K L (b i * algebraMap B L (s j)))
    (ev : B →ₐ[F] ℂ) (hne : ev (algebraMap (MvPolynomial σ F) B A.det) ≠ 0) :
    eval (Sum.elim (fun i => ev (algebraMap (MvPolynomial σ F) B (X i)))
      (Sum.elim (fun i => ev (basis i))
        (fun _ => (ev (algebraMap (MvPolynomial σ F) B A.det))⁻¹)))
      (traceChart ((MvPolynomial.map (algebraMap F ℂ)).mapMatrix A)
        (fun i => ∑ j, C (c j) * MvPolynomial.map (algebraMap F ℂ) (v j i))) =
        ∑ j, c j * ev (s j) := by
  rw [trace_chart_eval_sum _ (fun j i => MvPolynomial.map (algebraMap F ℂ) (v j i)) c]
  exact Finset.sum_congr rfl fun j _ => congrArg (c j * ·)
    (localized_trace_eval_field b basis hb (s j) A (v j) hA (hv j) ev hne)

end Q484.Projection
