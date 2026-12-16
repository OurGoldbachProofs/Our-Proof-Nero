import Mathlib

namespace Q484.Curve
open Filter Topology Polynomial

variable {E L : Type*} [Field E] [NontriviallyNormedField L]
    (e : E →+* L) (φ : E →+* Germ (𝓝 (0:L)) L)
    (ha : ∀ a, ∃ f : L → L, φ a = ↑f ∧ AnalyticAt L f 0 ∧ f 0 = e a)

include ha in
theorem arcPolynomial_eval (p : E[X]) (b : L) :
    ∃ f : L × L → L, AnalyticAt L f (0,b) ∧
      (∀ y, f (0,y) = p.eval₂ e y) ∧
      ∀ g : L → L, p.eval₂ φ (↑g) = (↑(fun z => f (z,g z)) : Germ (𝓝 (0:L)) L) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨f,hf,h0,hg⟩ := hp
    obtain ⟨v,hv,hv0,hvg⟩ := hq
    refine ⟨fun z => f z + v z,hf.add hv,?_,?_⟩
    · intro y
      simp only [eval₂_add,h0,hv0]
    · intro g
      rw [eval₂_add,hg,hvg,← Germ.coe_add]
      rfl
  | monomial n a =>
    obtain ⟨f,he,hf,h0⟩ := ha a
    rw [← C_mul_X_pow_eq_monomial]
    have hx : AnalyticAt L (fun z : L × L => f z.1) (0,b) :=
      hf.comp_of_eq ((ContinuousLinearMap.fst L L L).analyticAt _) rfl
    have hy : AnalyticAt L (fun z : L × L => z.2) (0,b) :=
      (ContinuousLinearMap.snd L L L).analyticAt _
    refine ⟨fun z => f z.1 * z.2 ^ n,hx.mul (hy.pow n),?_,?_⟩
    · intro y
      simp only [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,h0]
    · intro g
      rw [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,he,← Germ.coe_pow,← Germ.coe_mul]
      rfl

end Q484.Curve

