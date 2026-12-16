import Q484.MovingCompare.OrbitGridP
import Q484.MovingCompare.OrbitTruncation
import Q484.MovingCompare.OrbitPrincipalLoss
namespace Q484.MovingCompare
open Q484.Scales

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000 in
theorem orbit_primary {m D d u E dim len : ℕ} {R B : ℝ}
    (hm : 1 ≤ m) (hu : 1 ≤ u) (hlen : len ≤ u) (hdim : dim ≤ 2^(u/2))
    (hr : 16*(u:ℝ)^501 ≤ R) (hr' : 128*(u:ℝ) ≤ R)
    (hd : 1 ≤ d) (he : (E:ℝ) ≤ m*R^d) (hb : 1 ≤ B) (hB : B+1 ≤ 2^((m:ℝ)*R^d)) :
    let W := (m:ℝ)*R^d
    let M := ⌈precision 0 m D * R ^ ((d+2:ℕ):ℝ)⌉₊
    let δ := (1/2:ℝ)^(M/8)
    (gridM u E:ℝ) ≤ W*R ∧ (gridP u E:ℝ) ≤ W*R ∧
    u^400 ≤ 2*u+2*gridM u E+1 ∧ (2*u+2*gridM u E+1)*u^3 ≤ gridP u E ∧
    (dim:ℝ)^len * ((len+1:ℕ):ℝ) * (B+δ)^len * δ ≤ 1 / (2:ℝ)^(gridP u E+u+2) := by
  intro W M δ
  have hu' : 1 ≤ (u:ℝ) := by exact_mod_cast hu
  have hr₀ : 32 ≤ R := by linarith only [hu',hr']
  have hr₁ : 1 ≤ R := by linarith
  have hw : R ≤ W :=
    (le_self_pow₀ hr₁ (by omega : d ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hm))
  have hdim' : (dim:ℝ) ≤ 2^W := by
    have hu₂ : dim ≤ 2^u := hdim.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self u 2))
    refine (show (dim:ℝ) ≤ (2:ℝ)^u by exact_mod_cast hu₂).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hu',hr',hw])
  obtain ⟨hM,hP,h₁,h₂⟩ := orbit_grid_p hu hr hw he
  have hδ : δ ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine ⟨hM,(Nat.cast_le.mpr (by omega : gridP u E ≤ gridP u E+u+2)).trans hP,h₁,h₂,?_⟩
  exact orbit_principal_loss hu hlen (hr₁.trans hw) hdim' hb
    ((add_le_add le_rfl hδ).trans hB) (by unfold δ; positivity)
    (orbit_truncation (D := D) (d := d) hm hr₀)
    (by rw [mul_comm _ W]; exact mul_le_mul_of_nonneg_left (by linarith only [hr',hu']) (zero_le_one.trans (hr₁.trans hw))) hP

end Q484.MovingCompare
