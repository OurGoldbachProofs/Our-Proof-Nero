import Q484.Height.BernardiDisc
import Q484.Signed.SigmaDenominator

namespace Q484.Signed
open PowerSeries Filter Topology

theorem sigma_source_norm {K : Type*} [NormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {E : WeierstrassCurve K} {v : PowerSeries K} (d : SigmaFormalChart E v)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) :
    ∀ᶠ z : K in 𝓝 0, z ≠ 0 → ∀ P, d.atPoint z P →
      ‖z‖ ^ 2 * ‖sigmaPointX P‖ = 1 ∧ 1 < ‖sigmaPointX P‖ := by
  obtain ⟨_,A,B,ha,hb,h⟩ := d.bounds p h1 h3
  have small : ∀ᶠ z : K in 𝓝 0, ‖z‖ * B < 1 / 2 :=
    (show Continuous (fun z : K => ‖z‖ * B) by fun_prop).continuousAt
      |>.eventually (gt_mem_nhds (by norm_num))
  have tail : ∀ᶠ z : K in 𝓝 0, ‖z‖ ^ 2 * (2 * A) < 1 :=
    (show Continuous (fun z : K => ‖z‖ ^ 2 * (2 * A)) by fun_prop).continuousAt
      |>.eventually (gt_mem_nhds (by norm_num))
  have unit : ∀ᶠ z : K in 𝓝 0, ‖z‖ ^ 2 < 1 :=
    (show Continuous (fun z : K => ‖z‖ ^ 2) by fun_prop).continuousAt
      |>.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [Q484.Height.bernardi_disc_values p d h1 h3,small,tail,unit]
    with z hv hz ht hu
  intro nz P hp
  have hx := (hv nz).2.2 P hp
  have hz' : ‖z‖ * B < 1 := by linarith
  have val : SeriesValue z v (∑' i : ℕ, coeff i v * z ^ i) :=
    ⟨sigma_hasSum hb.le (a := fun i => coeff i v) h hz',
     sigma_absolute hb.le (a := fun i => coeff i v) h hz'⟩
  have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left A
  have bound : ‖∑' i : ℕ, coeff i v * z ^ i‖ ≤ 2 * A := by
    refine (norm_tsum_le_tsum_norm val.2).trans ((val.2.tsum_le_tsum ?_ hg).trans ?_)
    · intro i
      rw [norm_mul,norm_pow]
      calc
        _ ≤ A * B ^ i * ‖z‖ ^ i := mul_le_mul_of_nonneg_right (h i) (by positivity)
        _ = A * (‖z‖ * B) ^ i := by rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz.le i) ha.le
    · rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1:ℝ)/2 < 1)]
      norm_num <;> linarith
  have ho : SeriesValue z 1 1 := by simpa using SeriesValue.X_pow z 0
  have eq := hx.1.unique (ho.add ((SeriesValue.X_pow z 2).mul val)).1
  have he : ‖z‖ ^ 2 * ‖sigmaPointX P‖ = 1 := by
    rw [← norm_pow, ← norm_mul, eq, ← (show ‖(1 : K)‖ = 1 from norm_one)]
    apply sigma_disc_norm
    rw [add_sub_cancel_left,norm_mul,norm_pow,norm_one]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (by positivity)) ht
  refine ⟨he, ?_⟩
  by_contra! hle
  exact (lt_irrefl (1 : ℝ)) (calc
    1 = ‖z‖ ^ 2 * ‖sigmaPointX P‖ := he.symm
    _ ≤ ‖z‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
    _ < 1 := by simpa using hu)

end Q484.Signed
