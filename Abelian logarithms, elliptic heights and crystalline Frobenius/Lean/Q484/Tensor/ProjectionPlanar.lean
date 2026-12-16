import Q484.Tensor.PlanarPair
import Q484.Tensor.PlanarFinite
import Q484.Spectral.FinitePlanar

namespace Q484.Tensor
open Q484.Spectral MeasureTheory Real
open scoped Classical
noncomputable section

private theorem absProjInt (p q : ℝ × ℝ) :
    IntervalIntegrable (fun θ => |proj θ p - proj θ q|) volume 0 π :=
  ((proj_continuous p).sub (proj_continuous q)).abs.intervalIntegrable _ _

theorem δ_pair (p q : ℝ × ℝ) :
    δ {p,q} = (cartesianLength p q + cartesianLength q p)/2 := by
  have h : cartesianLength q p = cartesianLength p q := by
    unfold cartesianLength
    congr 1
    ring
  unfold δ
  simp only [width_pair]
  rw [planarPair,h]
  ring

theorem δ_triple (p q r : ℝ × ℝ) :
    δ {p,q,r} = (cartesianLength p q + cartesianLength r p + cartesianLength q r)/2 := by
  unfold δ
  simp only [width_triple]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add ((absProjInt p q).add (absProjInt q r)) (absProjInt r p),
    intervalIntegral.integral_add (absProjInt p q) (absProjInt q r),
    planarPair,planarPair,planarPair]
  ring

theorem δ_lower (p q r v : ℝ × ℝ) :
    cartesianLength q r ≤ δ {p,q,r,v} := by
  have h := intervalIntegral.integral_mono_on Real.pi_pos.le (absProjInt q r)
    (width_integrable {p,q,r,v} (by simp)) (fun θ _ => width_quad_lower p q r v θ)
  rw [planarPair] at h
  unfold δ
  linarith

theorem δ_tree (p q r v : ℝ × ℝ) :
    δ {p,q,r,v} ≤ cartesianLength p q + cartesianLength q r + cartesianLength r v := by
  have h := intervalIntegral.integral_mono_on Real.pi_pos.le
    (width_integrable {p,q,r,v} (by simp))
    (((absProjInt p q).add (absProjInt q r)).add (absProjInt r v))
    (fun θ _ => width_quad_upper p q r v θ)
  rw [intervalIntegral.integral_add ((absProjInt p q).add (absProjInt q r)) (absProjInt r v),
    intervalIntegral.integral_add (absProjInt p q) (absProjInt q r),
    planarPair,planarPair,planarPair] at h
  unfold δ
  linarith

def projectionPlanar {Γ : Type*} [Nonempty Γ]
    (system : Γ → WholePlane (finiteHullExtension δ))
    (shared : ∀ γ, (system γ).diagonals)
    (support : ∀ γ, (system γ).supportLaw)
    (comparison : fullComparison system) : PlanarInput Γ :=
  PlanarInput.ofFiniteATG δ δ_hull δ_pair δ_triple δ_lower δ_tree
    system shared support comparison

end
end Q484.Tensor
