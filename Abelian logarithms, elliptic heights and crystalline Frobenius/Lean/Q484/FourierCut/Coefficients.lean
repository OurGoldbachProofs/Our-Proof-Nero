import Q484.FourierCut.Chart
import Q484.FourierCut.Period
import Q484.FourierCut.Decay

namespace Q484.FourierCut

open Filter Topology UnitAddTorus Q484.Arch

/-- Uniform localization on a chart with a positive boundary buffer.
Only the real function on the chart, its complex slices and geometric
parameters occur as inputs. -/
theorem chart_coefficients {d q : ℕ} {η r B ρ δ : ℝ}
    {U : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → ℂ}
    (hη : 0 < η) (hr : 0 < r) (hq : (q : ℝ) * r ≤ η / 2)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hu : ∀ x ∈ U, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ)
    (hc : ∀ x, η < Metric.infDist x Uᶜ → ContinuousAt F x)
    (hb : ∀ x, η < Metric.infDist x Uᶜ → ‖F x‖ ≤ B)
    (han : ∀ (y : Fin d → ℝ) (i : Fin d) (t : ℝ),
      η < Metric.infDist (y + Pi.single i t) Uᶜ →
      ∃ G : ℂ → ℂ, DiffContOnCl ℂ G (Metric.ball (t : ℂ) ρ) ∧
        (∀ z ∈ Metric.sphere (t : ℂ) ρ, ‖G z‖ ≤ B) ∧
        (fun s : ℝ => F (y + Pi.single i s)) =ᶠ[𝓝 t] (fun s : ℝ => G s)) :
    ∃ g : C(UnitAddTorus (Fin d), ℂ),
      (∀ x, 3 * η ≤ Metric.infDist x Uᶜ →
        (fun y => g (torusProj y)) =ᶠ[𝓝 x] F) ∧
      (∀ u, ‖mFourierCoeff g u‖ ≤ B) ∧
      ∀ u, 0 < shellRadius u →
        ‖mFourierCoeff g u‖ ≤ B * (((q : ℝ) / ρ + 1 / r) / (shellRadius u : ℝ)) ^ q := by
  obtain ⟨g, hg, hp⟩ := exists_torus_periodization (chartCut_continuous hη hr hq hc)
    hδ (chartCut_support hη hr hq hu)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x hx
    have hxU : x ∈ U := by
      by_contra h
      rw [Metric.infDist_zero_of_mem (show x ∈ Uᶜ from h)] at hx
      linarith
    have hnear : ∀ᶠ y in 𝓝 x, ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1 := by
      apply eventually_all.mpr
      intro i
      apply (continuous_apply i).continuousAt.eventually
      exact isOpen_Ioo.eventually_mem ⟨hδ.trans_le (hu x hxU i).1,
        (hu x hxU i).2.trans_lt (by linarith)⟩
    filter_upwards [hnear, chartCut_recover (F := F) hη hr hq hx] with y hy he
    exact (hg y (fun i => Set.Ioo_subset_Icc_self (hy i))).trans he
  · apply norm_mFourierCoeff_le
    intro x
    obtain ⟨y, rfl⟩ := torusProj_surjective x
    obtain ⟨n, hn⟩ := hp y
    rw [hn.self_of_nhds]
    exact chartCut_norm hη hr hq hB hb _
  · apply torus_decay hr hρ hB (buffer_continuous U η) (buffer_norm_le_one U η) g.continuous
    intro x i t
    obtain ⟨y, rfl⟩ := torusProj_surjective x
    obtain ⟨n, hn⟩ := hp (y + Pi.single i t)
    let v := fun j => (n j : ℝ)
    obtain ⟨G, hd, hGb, he⟩ := chartCut_axis hη hr hq hB han (y - v) i t
    refine ⟨y - v, G, hd, hGb, ?_⟩
    have hcont : Continuous (fun s : ℝ => y + Pi.single i s) :=
      continuous_const.add (axisSingle_continuous i)
    filter_upwards [hcont.continuousAt.eventually hn, he] with s hs h
    unfold axisLine
    rw [← torusProj_add_single]
    refine hs.trans ?_
    change chartCut U η r q F (y + Pi.single i s - v) = _
    rw [add_sub_right_comm]
    exact h

end Q484.FourierCut
