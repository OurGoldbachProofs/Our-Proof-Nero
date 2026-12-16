import Q484.Readout.RationalAction
import Q484.Readout.Extension
import Q484.Readout.PolynomialAction

namespace Q484.Readout
open MvPolynomial Matrix

noncomputable def complexSpan {σ : Type} (W : Submodule ℚ (σ → ℚ)) :
    Submodule ℂ (σ → ℂ) :=
  Submodule.span ℂ ((fun v : σ → ℚ => fun i => (v i : ℂ)) '' (W : Set (σ → ℚ)))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem stable_of_rational_integral (k : ℕ)
    (W : Submodule ℚ ((Fin k → Unit ⊕ ι ⊕ (ι × ι)) → ℚ))
    (h : ∀ u : ι → ℤ, ∀ x ∈ W, rationalTensorShear k (fun i => (u i : ℚ)) x ∈ W) :
    ∀ u : ι → ℂ, ∀ x ∈ complexSpan W, tensorShear k u x ∈ complexSpan W := by
  intro u x hx
  let p := fun i => ∑ j, (tensorShearPolynomial k i j).map (algebraMap ℚ ℂ) * C (x j)
  have he (z : ι → ℂ) : (fun i => eval z (p i)) = tensorShear k z x := by
    funext i
    have hm := congrFun (LinearMap.toMatrix'_mulVec (tensorShear k z).toLinearMap x) i
    refine Eq.trans ?_ hm
    simp only [p, map_sum, map_mul, eval_C, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_map, ← tensorShearPolynomial_aeval]
    rfl
  rw [← he]
  apply eval_mem_of_integral
  intro a
  rw [he]
  let T := (tensorShear k (fun i => (a i : ℂ))).toLinearMap
  suffices complexSpan W ≤ (complexSpan W).comap T from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨v, hv, rfl⟩
  change tensorShear k (fun i => (a i : ℂ)) (fun i => (v i : ℂ)) ∈ complexSpan W
  have hc := tensorShear_ratCast k (fun i => (a i : ℚ)) v
  simp only [Rat.cast_intCast] at hc
  rw [hc]
  exact Submodule.subset_span ⟨_, h a v hv, rfl⟩

end Q484.Readout
