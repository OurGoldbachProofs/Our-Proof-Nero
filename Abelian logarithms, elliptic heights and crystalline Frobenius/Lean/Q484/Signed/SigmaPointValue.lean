import Q484.Signed.SigmaProduct

namespace Q484.Signed
open PowerSeries

variable {K : Type*} [NormedField K] {z a b c : K} {t w regular : PowerSeries K}

theorem SeriesValue.const (z a : K) : SeriesValue z (C a) a := by
  constructor
  · convert hasSum_single 0 (f := fun n : ℕ => coeff n (C a) * z ^ n)
      (by intro n hn; simp [coeff_C, hn]) using 1
    simp
  · exact (hasSum_single 0 (by intro n hn; simp [coeff_C, hn])).summable

theorem SeriesValue.add (ht : SeriesValue z t a) (hw : SeriesValue z w b) :
    SeriesValue z (t + w) (a + b) := by
  constructor
  · simpa only [map_add, add_mul] using ht.1.add hw.1
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (ht.2.add hw.2)
    intro n
    simp only [map_add, add_mul]
    exact norm_add_le _ _

theorem SeriesValue.unique_of_eq (ht : SeriesValue z t a) (hw : SeriesValue z w b)
    (he : t = w) : a = b := by
  subst w
  exact ht.1.unique hw.1

variable [CompleteSpace K]

theorem sigma_point_value (E : WeierstrassCurve K) (h1 : E.a₁ = 0) (h3 : E.a₃ = 0)
    (ht : SeriesValue z t a) (hw : SeriesValue z w b) (hr : SeriesValue z regular c)
    (hz : z ≠ 0) (hb : b ≠ 0)
    (hx : (1 + X ^ 2 * regular) * w = X ^ 2 * t)
    (he : w = t ^ 3 + C E.a₂ * t ^ 2 * w + C E.a₄ * t * w ^ 2 + C E.a₆ * w ^ 3) :
    (z⁻¹) ^ 2 + c = a / b ∧
    WeierstrassCurve.Affine.Equation E ((z⁻¹) ^ 2 + c) (-1 / b) := by
  have ho : SeriesValue z 1 1 := by simpa using SeriesValue.X_pow z 0
  have hZ := SeriesValue.X_pow z 2
  have hcoord := ((ho.add (hZ.mul hr)).mul hw).unique_of_eq (hZ.mul ht) hx
  have hval : (z⁻¹) ^ 2 + c = a / b := by
    field_simp
    linear_combination hcoord
  have hcurve := hw.unique_of_eq ((((ht.pow 3).add
    (((SeriesValue.const z E.a₂).mul (ht.pow 2)).mul hw)).add
    (((SeriesValue.const z E.a₄).mul ht).mul (hw.pow 2))).add
    ((SeriesValue.const z E.a₆).mul (hw.pow 3))) he
  refine ⟨hval, ?_⟩
  rw [hval, WeierstrassCurve.Affine.equation_iff, h1, h3]
  simp only [zero_mul, add_zero]
  field_simp
  linear_combination hcurve

end Q484.Signed
