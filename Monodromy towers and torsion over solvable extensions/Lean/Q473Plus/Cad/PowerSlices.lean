import Q473Plus.Cad.CoordinateSlices

open Set
open scoped NNReal ENNReal

namespace Q473Plus.Cad

variable {k : Type*} [NontriviallyNormedField k] [CompleteSpace k] [MeasurableSpace k]

theorem power_slices {n : ℕ} {f : (Fin n → k) → k}
    {p : FormalMultilinearSeries k (Fin n → k) k} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p 0 r)
    (δ : ℝ≥0) (hδ : 0 < δ) (hr : (δ : ℝ≥0∞) + δ + δ < r) :
    discSlices (Metric.eball (0 : k) δ) n f := by
  apply coordinate_slices
  intro a ha i x hx
  have hn : (‖a‖₊ : ℝ≥0∞) < δ := by
    rw [ENNReal.coe_lt_coe]
    change ‖a‖ < (δ : ℝ)
    apply (pi_norm_lt_iff (show (0 : ℝ) < δ from hδ)).2
    intro j
    have hh : edist (a j) 0 < (δ : ℝ≥0∞) := ha j
    rw [eDist_eq_eNorm_sub, sub_zero, eNorm_eq_nnNorm, ENNReal.coe_lt_coe] at hh
    exact hh
  have he := hf.changeOrigin (hn.trans_le ((show (δ : ℝ≥0∞) ≤ δ + δ + δ from
    le_add_left le_rfl).trans hr.le))
  rw [zero_add] at he
  let u := ContinuousLinearMap.single k (fun _ : Fin n => k) i
  have hu : ‖u‖ₑ = 1 := by
    rw [eNorm_eq_nnNorm, show ‖u‖₊ = 1 from Subtype.ext
      (ContinuousLinearMap.norm_single k (fun _ : Fin n => k) i), ENNReal.coe_one]
  have ht := he.comp_sub (u x - a)
  rw [add_sub_cancel] at ht
  have hp := ht.compContinuousLinearMap (u := u) (x := x)
  rw [hu, div_one] at hp
  have heq : (fun z => f (z - (u x - a))) ∘ u =
      (fun t => f (a + Pi.single i (t-x))) := by
    funext t
    change f (u t - (u x - a)) = f (a + u (t-x))
    rw [map_sub]
    congr 1
    abel
  rw [heq] at hp
  refine ⟨_, _, hp, fun y hy => ?_⟩
  change edist y x < r - (‖a‖₊ : ℝ≥0∞)
  have hdist : edist y x ≤ (δ : ℝ≥0∞) + δ :=
    (edist_triangle y 0 x).trans (add_le_add
      (show edist y 0 < (δ : ℝ≥0∞) from hy).le
      (by rw [edist_comm]; exact (show edist x 0 < (δ : ℝ≥0∞) from hx).le))
  exact lt_of_not_ge fun h =>
    (not_le_of_gt hr) ((tsub_le_iff_right.mp h).trans (add_le_add hdist hn.le))

end Q473Plus.Cad
