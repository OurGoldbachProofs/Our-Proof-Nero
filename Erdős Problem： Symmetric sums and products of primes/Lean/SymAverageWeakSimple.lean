import SymAverageFactorEigen
open MeasureTheory Filter
namespace Sym.Average
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {T : Ω → Ω}
theorem square_simple (hT : Ergodic T μ)
    (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (hU : ∀ f, ∀ᵐ x ∂μ, U f x = f (T x)) :
    ∀ c : ℂ, ∀ f g : Lp ℂ 2 μ, U f = c • f → U g = c • g → f ≠ 0 → ∃ d : ℂ, g = d • f := by
  intro c f g hf hg ne
  have hc : ‖c‖ = 1 := by
    have he := U.norm_map f
    rw [hf,norm_smul] at he
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr ne) (he.trans (one_mul _).symm)
  have heigen : ∀ h : Lp ℂ 2 μ, U h = c • h → ∀ᵐ x ∂μ, h (T x) = c * h x := by
    intro h e
    have a := hU h
    rw [e] at a
    filter_upwards [a,Lp.coeFn_smul c h] with x hx eq
    exact hx.symm.trans eq
  have nz : ¬ f =ᵐ[μ] (fun _ => (0:ℂ)) := by
    intro h
    apply ne; apply Lp.ext; filter_upwards [h,Lp.coeFn_zero ℂ 2 μ] with x hx hz; exact hx.trans hz.symm
  obtain ⟨d,hd⟩ := eigen_mult hT hc (Lp.aestronglyMeasurable f).aemeasurable
    (heigen _ hf) nz (Lp.aestronglyMeasurable g).aemeasurable (heigen _ hg)
  refine ⟨d,Lp.ext ?_⟩
  filter_upwards [hd,Lp.coeFn_smul d f] with x h1 h2
  exact h1.trans h2.symm
#print axioms square_simple
end Sym.Average


