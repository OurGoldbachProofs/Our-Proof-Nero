import Q484.Tubes.AmbientLabel
import Q484.Tubes.AnalyticCount

open AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct

namespace Q484.Tubes
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {E : VectorExtension A}

set_option maxHeartbeats 3000000 in
theorem ambient_polar_count
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) {n g : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (basis : Module.Basis (Fin (g+1)) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (inc : ∀ z : exp.ker, comparison (1 ⊗ₜ[ℤ] z) = (z : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)))
    (w : fieldRows E.total ℂ → ℝ)
    (hne : ∃ x, w (label exp basis comparison x) ≠ 0)
    (hloc : ∀ x : Fin (g+1) → ℝ, ∃ (k M : ℕ)
      (U : (ambientBase E.total ℂ).left.Opens)
      (s : Γ((ambientBase E.total ℂ).left, U))
      (z : Fin k → Γ((ambientBase E.total ℂ).left, U)),
      pointSupport _ (ambientBasePoint (label exp basis comparison x).toMul) ∈ U ∧
      ∀ (p : fieldRows E.total ℂ) (hp : pointSupport _ (ambientBasePoint p.toMul) ∈ U),
      w p = ((Real.sqrt (1 + ∑ a, ‖sectionValue U (z a) (ambientBasePoint p.toMul).left hp‖ ^ 2))⁻¹ : ℝ)^M *
        ‖sectionValue U s (ambientBasePoint p.toMul).left hp‖)
    (b : Fin (g+1) → ℝ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N : ℕ) (R eps : ℝ), 0 < N → 1 ≤ R →
      eps ≤ (R ^ c)⁻¹ → 1 / (N : ℝ) ≤ eps →
      ∀ a : ℝ, |a| ≤ 1 →
      ∀ (H : Type) [Fintype H] (e : H ≃ (Fin (g+1) → Fin N)),
      (polarRows e (w ∘ label exp basis comparison) b a eps).card ≤
        ⌊C * (R ^ B)⁻¹ * (N : ℝ)^(g+1)⌋₊ := by
  apply analytic_polar_count exp basis comparison inc w hne _ b B hB
  intro x
  classical
  obtain ⟨k,M,U,s,z,hx,hw⟩ := hloc x
  obtain ⟨h,ha,he⟩ := ambient_label hexp t basis comparison U s x hx
  choose F hF hf using fun a => ambient_label hexp t basis comparison U (z a) x hx
  let m := fun y : Fin (g+1) → ℝ =>
    ((Real.sqrt (1 + ∑ a, ‖F a (complexify y)‖ ^ 2))⁻¹ : ℝ)^M
  have hreal (a : Fin k) : ContDiffAt ℝ 1 (fun y => F a (complexify y)) x :=
    (analytic_real_labels (x := x) (h := F a) (hF a)).contDiffAt
  have hs : ContDiffAt ℝ 1 (fun y => 1 + ∑ a, ‖F a (complexify y)‖ ^ 2) x :=
    contDiffAt_const.add (ContDiffAt.sum (f := fun a y => ‖F a (complexify y)‖ ^ 2)
      (fun a _ => (hreal a).norm_sq ℂ))
  refine ⟨m,h,((hs.sqrt (by dsimp; positivity)).inv (by dsimp; positivity)).pow M,
    by unfold m; positivity,ha,?_⟩
  filter_upwards [he, Filter.eventually_all.mpr hf] with y hy hfy
  obtain ⟨hp, hi⟩ := hy
  have hcoord (a : Fin k) : F a (complexify y) =
      sectionValue U (z a) (ambientBasePoint (label exp basis comparison y).toMul).left hp :=
    (hfy a).choose_spec
  have hval : h (complexify y) =
      sectionValue U s (ambientBasePoint (label exp basis comparison y).toMul).left hp := hi
  rw [hw _ hp]
  unfold m
  simp only [hcoord,hval]

end Q484.Tubes
