import Q484.Curve.ArcPolynomialEval
import Q484.Curve.ArcImplicit

namespace Q484.Curve
open Filter Topology Polynomial

variable {E L : Type*} [Field E] [NontriviallyNormedField L]
    (e : E →+* L) (φ : E →+* Germ (𝓝 (0:L)) L)
    (ha : ∀ a, ∃ f : L → L, φ a = ↑f ∧ AnalyticAt L f 0 ∧ f 0 = e a)

include ha in
theorem arcPolynomial [CharZero L] [CompleteSpace L] (p : E[X]) (b : L)
    (h0 : p.eval₂ e b = 0) (hd : p.derivative.eval₂ e b ≠ 0) :
    ∃ g : L → L, AnalyticAt L g 0 ∧ g 0 = b ∧ p.eval₂ φ (↑g) = 0 := by
  obtain ⟨f,hf,he,hg⟩ := arcPolynomial_eval e φ ha p b
  have hd' : deriv (fun y => f (0,y)) b ≠ 0 := by
    have hv : (fun y => f (0,y)) = fun y => (p.map e).eval y := by
      funext y
      simp only [he,eval_map]
    rw [hv, ((p.map e).hasDerivAt b).deriv, derivative_map,eval_map]
    exact hd
  obtain ⟨g,ha',hb,hr⟩ := arcImplicit f b hf ((he b).trans h0) hd'
  refine ⟨g,ha',hb,?_⟩
  rw [hg,← Germ.coe_zero]
  exact Germ.coe_eq.mpr hr

end Q484.Curve


