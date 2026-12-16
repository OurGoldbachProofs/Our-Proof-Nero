import Q484.Curve.MultiImplicit
import Q484.Curve.MultiAnalyticEval

namespace Q484.Curve
open Filter Topology Polynomial
variable {L : Type*} [NontriviallyNormedField L]
variable {ι F : Type*} [Fintype ι] [Field F] (e : F →+* L)
variable [CompleteSpace L]
theorem multiSimpleRoot (P : (MvPolynomial ι F)[X]) (p : ι → L) (y : L)
    (h0 : P.eval₂ (MvPolynomial.eval₂Hom e p) y = 0)
    (hd : P.derivative.eval₂ (MvPolynomial.eval₂Hom e p) y ≠ 0) :
    ∃ g : (ι → L) → L, AnalyticAt L g p ∧ g p = y ∧
      ∀ᶠ z in 𝓝 p, P.eval₂ (MvPolynomial.eval₂Hom e z) (g z) = 0 := by
  let f := fun z : (ι → L) × L => P.eval₂ (MvPolynomial.eval₂Hom e (z.1 + p)) z.2
  have hf : AnalyticAt L f (0,y) := by
    unfold f
    clear h0 hd
    induction P using Polynomial.induction_on' with
    | add a b ha hb =>
      simp only [eval₂_add]
      exact ha.add hb
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial]
      simp only [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
      have hi : AnalyticAt L (fun z : (ι → L) × L => z.1 + p) (0,y) :=
        ((ContinuousLinearMap.fst L (ι → L) L).analyticAt _).add analyticAt_const
      exact ((multiAnalyticEval e a p).comp_of_eq hi (zero_add _)).mul
        (((ContinuousLinearMap.snd L (ι → L) L).analyticAt _).pow n)
  have df : deriv (fun b => f (0,b)) y ≠ 0 := by
    have he : (fun b => f (0,b)) = fun b => (P.map (MvPolynomial.eval₂Hom e p)).eval b := by
      funext b
      simp only [f,zero_add,eval_map]
    rw [he, ((P.map _).hasDerivAt y).deriv, derivative_map,eval_map]
    exact hd
  obtain ⟨g,hg,hy,hr⟩ := multiImplicit f y hf (by simpa only [f,zero_add] using h0) df
  have ht : AnalyticAt L (fun z => z - p) p := analyticAt_id.sub analyticAt_const
  refine ⟨fun z => g (z-p),hg.comp_of_eq ht (sub_self _),by simpa only [sub_self] using hy,?_⟩
  have h : Tendsto (fun z => z - p) (𝓝 p) (𝓝 0) := by
    simpa only [sub_self] using ht.continuousAt.tendsto
  filter_upwards [h.eventually hr] with z hz
  simpa only [f,sub_add_cancel] using hz

end Q484.Curve

