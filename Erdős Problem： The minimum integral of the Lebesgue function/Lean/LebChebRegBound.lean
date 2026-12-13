import Mathlib
open Real
namespace Leb
private theorem cos_increment {a b : ℝ} (ha : 0 < a) (hb : b < π) (h : a < b) :
    ∃ c, a < c ∧ c < b ∧ |cos b - cos a| = sin c * |b - a| := by
  obtain ⟨c,⟨lo,hi⟩,eq⟩ := exists_hasDerivAt_eq_slope cos (fun x => -sin x) h
    continuous_cos.continuousOn (fun x _ => hasDerivAt_cos x)
  refine ⟨c,lo,hi,?_⟩
  have e : -sin c * (b - a) = cos b - cos a :=
    (eq_div_iff (sub_ne_zero.mpr h.ne')).mp eq
  rw [← e, abs_mul, abs_neg, abs_of_pos (sin_pos_of_pos_of_lt_pi (ha.trans lo) (hi.trans hb))]

theorem reg_bound {θ t : ℝ} (hθ : 0 < θ) (hp : θ < π) (ht : 0 < t) (htp : t < π) :
    |sin t / |cos t - cos θ| - 1 / (|t - θ|)| * sin θ ≤ π := by
  by_cases e : t = θ
  · simp [e,pi_pos.le]
  have d : 0 < |t - θ| := abs_pos.mpr (sub_ne_zero.mpr e)
  have st := sin_pos_of_pos_of_lt_pi ht htp
  have sθ := sin_pos_of_pos_of_lt_pi hθ hp
  have mid := sin_pos_of_pos_of_lt_pi (show 0 < (t+θ)/2 by linarith)
    (by linarith : (t+θ)/2 < π)
  have m : sin θ ≤ 2 * sin ((t+θ)/2) := by
    have h := mul_le_mul_of_nonneg_left (cos_le_one ((t-θ)/2)) (by positivity : 0 ≤ 2 * sin ((t+θ)/2))
    rw [← sin_add_sin] at h
    linarith
  have j := mul_abs_le_abs_sin (show |(t-θ)/2| ≤ π / 2 by
    exact abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at j
  have bound : |t-θ| * sin θ ≤ π * |cos t - cos θ| := by
    rw [cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_of_pos mid,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := mul_le_mul m j (by positivity) (by positivity)
    field_simp at h
    nlinarith
  have cp : 0 < |cos t - cos θ| := pos_of_mul_pos_right
    ((mul_pos d sθ).trans_le bound) pi_pos.le
  have ex : ∃ c, |cos t - cos θ| = sin c * |t - θ| ∧ |t-c| ≤ |t-θ| := by
    rcases lt_or_gt_of_ne e with h|h
    · obtain ⟨c,lo,hi,eq⟩ := cos_increment ht hp h
      rw [abs_sub_comm (cos θ),abs_sub_comm θ] at eq
      refine ⟨c,eq,?_⟩
      rw [abs_of_neg (sub_neg.mpr lo),abs_of_neg (sub_neg.mpr h)]
      linarith
    · obtain ⟨c,lo,hi,eq⟩ := cos_increment hθ htp h
      refine ⟨c,eq,?_⟩
      rw [abs_of_pos (sub_pos.mpr hi),abs_of_pos (sub_pos.mpr h)]
      linarith
  obtain ⟨c,eq,dist⟩ := ex
  have E : sin t / |cos t - cos θ| - 1 / |t - θ| = (sin t - sin c) / |cos t - cos θ| := by
    field_simp
    nlinarith
  rw [E,abs_div,abs_abs,div_mul_eq_mul_div,div_le_iff₀ cp]
  exact (mul_le_mul_of_nonneg_right ((abs_sin_sub_sin_le t c).trans dist) sθ.le).trans bound
#print axioms reg_bound
end Leb
