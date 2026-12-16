import Q484.Geometry.InverseCoordinates

namespace Q484.Curve
open Q484.Geometry Filter Topology

theorem analytic_reparam {F R L : Type*} [Field F] [CommRing R] [Algebra F R]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [Algebra F L]
    (x : L → R →ₐ[F] L) (ha : ∀ a, AnalyticAt L (fun z => x z a) 0)
    (t : R) (ht : deriv (fun z => x z t) 0 ≠ 0) :
    ∃ u : L → L, AnalyticAt L u 0 ∧ u 0 = 0 ∧
      (∀ a, AnalyticAt L (fun z => x (u z) a) 0) ∧
      (fun z => x (u z) t) =ᶠ[𝓝 0] (fun z => x 0 t + z) ∧
      u ∘ (fun z => x z t - x 0 t) =ᶠ[𝓝 0] id := by
  let d := deriv (fun z => x z t) 0
  have hd : d ≠ 0 := ht
  let g := fun z : L => d⁻¹ * (x z t - x 0 t)
  have hg : AnalyticAt L g 0 := analyticAt_const.mul ((ha t).sub analyticAt_const)
  have h0 : g 0 = 0 := by simp [g]
  have hder : HasDerivAt g 1 0 := by
    have h : HasDerivAt g (d⁻¹ * d) 0 :=
      ((ha t).differentiableAt.hasDerivAt.sub_const (x 0 t)).const_mul d⁻¹
    rwa [inv_mul_cancel₀ hd] at h
  have he : fderiv L g 0 = ContinuousLinearMap.id L L := by
    have h1 : fderiv L g 0 1 = 1 := hder.deriv
    apply ContinuousLinearMap.ext
    intro z
    calc
      fderiv L g 0 z = fderiv L g 0 (z • (1 : L)) := by simp
      _ = z := by rw [map_smul,h1,smul_eq_mul,mul_one]
      _ = (ContinuousLinearMap.id L L) z := rfl
  have hs : HasStrictFDerivAt g (ContinuousLinearMap.id L L) 0 := by
    rw [← he]
    exact hg.hasStrictFDerivAt
  obtain ⟨v,_,hv,hr,hl,han⟩ := inverse_coordinates h0 hs
  let u := fun z : L => v (d⁻¹ * z)
  have hu : AnalyticAt L u 0 :=
    (han hg).comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero d⁻¹)
  have hu0 : u 0 = 0 := by simp [u,hv]
  refine ⟨u,hu,hu0,fun a => (ha a).comp_of_eq hu hu0,?_,hl⟩
  have hm : Tendsto (fun z : L => d⁻¹ * z) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := d⁻¹)).mul
      (show Tendsto (fun z : L => z) (𝓝 0) (𝓝 0) from tendsto_id)
  filter_upwards [hm.eventually hr] with z hz
  change d⁻¹ * (x (u z) t - x 0 t) = d⁻¹ * z at hz
  have h := mul_left_cancel₀ (inv_ne_zero hd) hz
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

end Q484.Curve


