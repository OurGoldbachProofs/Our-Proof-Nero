import SymAverageFactorCount
import SymAverageFactorEigen
open MeasureTheory Filter
namespace Sym.Average
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)]

theorem eigen_pre (hT : Ergodic T μ) (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (hU : ∀ f, ∀ᵐ x ∂μ, U f x = f (T x)) :
    ∃ (ι : Type) (_ : Countable ι) (a : ι → AddCircle (1:ℝ)) (z : Ω → ι → AddCircle (1:ℝ)),
      Measurable z ∧ (∀ᵐ x ∂μ, z (T x) = z x + a) ∧
      ∀ c : ℂ, ∀ f, U f = c • f →
      ∃ b : (ι → AddCircle (1:ℝ)) → ℂ, Continuous b ∧ ∀ᵐ x ∂μ, f x = b (z x) := by
  let E := {c : ℂ | ∃ f : Lp ℂ 2 μ, f ≠ 0 ∧ U f = c • f}
  letI : Countable E := (countable_eigenvalues U.toLinearIsometry).to_subtype
  choose v hv he using fun c : E => c.property
  have unit (c : E) : ‖c.val‖ = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr (hv c))
    rw [one_mul, ← norm_smul, ← he c, U.norm_map]
  have law (c : ℂ) (f : Lp ℂ 2 μ) (h : U f = c • f) :
      ∀ᵐ x ∂μ, f (T x) = c * f x := by
    have e := hU f
    rw [h] at e
    filter_upwards [e,Lp.coeFn_smul c f] with x hx hy
    exact hx.symm.trans hy
  have nz (c : E) : ¬ (v c : Ω → ℂ) =ᵐ[μ] (fun _ => 0) := by
    intro h
    exact hv c (Lp.ext (h.trans (Lp.coeFn_zero ℂ 2 μ).symm))
  choose a z b mz cb add val using fun c : E =>
    eigen_circle hT (unit c) (Lp.aestronglyMeasurable (v c)).aemeasurable
      (law _ _ (he c)) (nz c)
  refine ⟨E,inferInstance,a,fun x c => z c x,Measurable.of_eval mz,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr add] with x hx
    exact funext hx
  · intro c f h
    by_cases hf : f = 0
    · subst f
      exact ⟨fun _ => 0,continuous_const,(Lp.coeFn_zero ℂ 2 μ)⟩
    let i : E := ⟨c,f,hf,h⟩
    obtain ⟨d,hd⟩ := eigen_mult hT (unit i) (Lp.aestronglyMeasurable (v i)).aemeasurable
      (law _ _ (he i)) (nz i) (Lp.aestronglyMeasurable f).aemeasurable (law _ _ h)
    refine ⟨fun y => d * b i (y i),continuous_const.mul ((cb i).comp (continuous_apply i)),?_⟩
    filter_upwards [hd,val i] with x hx hx'
    rw [hx,hx']
#print axioms eigen_pre
end Sym.Average
