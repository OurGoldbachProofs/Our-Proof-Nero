import Q484.Tubes.Labels
import Q484.Tubes.Lipschitz
import Q484.Tubes.Periodic
import Q484.Tubes.AffineFrame

namespace Q484.Tubes
open scoped TensorProduct NNReal Topology
open Module Q484.PositiveSection Filter

theorem label_lipschitz {d : ℕ} {V G : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup G] (exp : V →+ G) (basis : Module.Basis (Fin d) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] V)
    (inc : ∀ z : exp.ker, comparison (1 ⊗ₜ[ℤ] z) = (z : V)) (w : G → ℝ)
    (hloc : ∀ x : Fin d → ℝ, ∃ (g : (Fin d → ℝ) → ℝ) (h : (Fin d → ℝ) → ℂ),
      ContDiffAt ℝ 1 g x ∧ ContDiffAt ℝ 1 h x ∧
      ∀ᶠ y in 𝓝 x, w (label exp basis comparison y) = g y * ‖h y‖) :
    ∃ L : ℝ≥0, LipschitzWith L (w ∘ label exp basis comparison) := by
  apply periodicLipschitz
  · intro x z
    exact congrArg w (label_periodic exp basis comparison inc x z)
  · intro K hK
    exact lipschitzOn_factor_norm hK _ (fun x _ => hloc x)

theorem affine_factor {F B I E : Type*} [Field F] [Algebra F ℂ] [CommRing B] [Algebra F B]
    [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : I → B) (φ : E → B →ₐ[F] ℂ) (M : ℕ) (s : B) (x : E)
    (f : E → ℝ) (hf : ∀ᶠ y in 𝓝 x, f y = ‖affineEval z M s (φ y)‖)
    (hφ : ∀ i, ContDiffAt ℝ 1 (fun y => φ y (z i)) x)
    (hs : ContDiffAt ℝ 1 (fun y => φ y s) x) :
    ∃ (g : E → ℝ) (h : E → ℂ), ContDiffAt ℝ 1 g x ∧ ContDiffAt ℝ 1 h x ∧
      ∀ᶠ y in 𝓝 x, f y = g y * ‖h y‖ := by
  refine ⟨_,_,contDiffAt_frame_weight z φ M x hφ,hs,?_⟩
  filter_upwards [hf] with y hy
  exact hy.trans (norm_affineEval_weight z M s (φ y))

end Q484.Tubes
