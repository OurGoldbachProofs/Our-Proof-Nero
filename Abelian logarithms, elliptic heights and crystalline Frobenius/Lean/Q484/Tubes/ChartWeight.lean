import Q484.Tubes.ChartLabel
import Q484.Tubes.RealDirection
import Q484.Tubes.RealLabels

open AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct

namespace Q484.Tubes
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {E : VectorExtension A}

set_option maxHeartbeats 2500000 in
theorem chart_weight
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) {n d : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (basis : Module.Basis (Fin d) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    {ρ : Type} [Fintype ρ] (C : RegularChart E.total E.origin ρ)
    (x : Fin d → ℝ)
    (hx : (label exp basis comparison x).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U)
    (i : ρ) (k M : ℕ) (j : Fin k → ρ) (w : fieldRows E.total ℂ → ℝ)
    (hw : ∀ (p : fieldRows E.total ℂ) (hp : p.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U),
      w p = ((Real.sqrt (1 + ∑ a, ‖C.eval p.toMul hp (j a)‖ ^ 2))⁻¹ : ℝ)^M *
        ‖C.eval p.toMul hp i‖) :
    ∃ (m : (Fin d → ℝ) → ℝ) (h : (Fin d → ℂ) → ℂ),
      ContDiffAt ℝ 1 m x ∧ 0 < m x ∧ AnalyticAt ℂ h (complexify x) ∧
      ∀ᶠ y in 𝓝 x, w (label exp basis comparison y) = m y * ‖h (complexify y)‖ := by
  classical
  choose F hF he using chart_label hexp t basis comparison C x hx
  let m := fun y : Fin d → ℝ =>
    ((Real.sqrt (1 + ∑ a, ‖F (j a) (complexify y)‖ ^ 2))⁻¹ : ℝ)^M
  have hreal (a : Fin k) : ContDiffAt ℝ 1 (fun y => F (j a) (complexify y)) x :=
    (analytic_real_labels (x := x) (h := F (j a)) (hF _)).contDiffAt
  have hs : ContDiffAt ℝ 1 (fun y => 1 + ∑ a, ‖F (j a) (complexify y)‖ ^ 2) x :=
    contDiffAt_const.add (ContDiffAt.sum (f := fun a y => ‖F (j a) (complexify y)‖ ^ 2)
      (fun a _ => (hreal a).norm_sq ℂ))
  refine ⟨m,F i,((hs.sqrt (by dsimp; positivity)).inv (by dsimp; positivity)).pow M,
    by unfold m; positivity,hF i,?_⟩
  filter_upwards [Filter.eventually_all.mpr he] with y hy
  obtain ⟨hp, hi⟩ := hy i
  have hcoord (a : ρ) : F a (complexify y) =
      C.eval (label exp basis comparison y).toMul hp a := (hy a).choose_spec
  rw [hw _ hp]
  unfold m
  simp only [hcoord]

end Q484.Tubes
