import Q484.MovingCompare.OrbitPrimary
import Q484.MovingCompare.OrbitSeparateScale

namespace Q484.MovingCompare
open Q484.Scales Filter

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000 in
theorem eventual_orbit_primary {m D : ℕ → ℕ} (h : PaperScale m D)
    {k d : ℕ} (hk : 0 < k) (hd : 1 ≤ d) :
    ∀ᶠ i in atTop,
      let u := auxU k (m i)
      let R := smoothR (m i)
      let W := (m i:ℝ)*R^d
      let M := ⌈precision 0 (m i) (D i) * R ^ ((d+2:ℕ):ℝ)⌉₊
      let δ := (1/2:ℝ)^(M/8)
      ∀ {dim E : ℕ} {B : ℝ}, dim ≤ 2^(u/2) → (E:ℝ) ≤ W → 1 ≤ B → B+1 ≤ 2^W →
      (gridM u E:ℝ) ≤ W*R ∧ (gridP u E:ℝ) ≤ W*R ∧
      u^400 ≤ 2*u+2*gridM u E+1 ∧ (2*u+2*gridM u E+1)*u^3 ≤ gridP u E ∧
      (dim:ℝ)^(k*(3*2^k)) * ((k*(3*2^k)+1:ℕ):ℝ) * (B+δ)^(k*(3*2^k)) * δ ≤
        1 / (2:ℝ)^(gridP u E+u+2) := by
  filter_upwards [h.m_top.eventually (eventually_ge_atTop 1),
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop (k*(3*2^k))),
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 1),
    (h.U_R k ((501:ℕ):ℝ) (show (0:ℝ) < 1 by norm_num)).def
      (show (0:ℝ) < 1/128 by norm_num)] with i hm hl hu hlim
  intro u R W M δ dim E B hdim he hb hB
  have hR : 128*(u:ℝ)^501 ≤ R := by
    have hn : 0 ≤ (auxU k (m i):ℝ)^((501:ℕ):ℝ) := by positivity
    rw [Real.rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hn,
      abs_of_nonneg (smoothR_pos _).le,one_div,inv_mul_eq_div,Real.rpow_natCast] at hlim
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<128)).mp hlim
  have hu' : 1 ≤ (u:ℝ) := by exact_mod_cast (show 1 ≤ u from hu)
  have hu₀ : (u:ℝ) ≤ (u:ℝ)^501 := le_self_pow₀ hu' (by decide)
  exact orbit_primary (D := D i) hm hu hl hdim (by linarith only [hR,hu₀,hu'])
    (by linarith only [hR,hu₀]) hd he hb hB

end Q484.MovingCompare
