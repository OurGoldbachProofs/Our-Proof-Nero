import Q484.MovingCompare.OrbitRegisterPrecision
import Q484.FourierCut.MassScale

namespace Q484.MovingCompare
open Q484.FourierCut Q484.Scales Filter

theorem eventual_orbit_mass_precision {m D : ℕ → ℕ} (scale : PaperScale m D)
    {a α : ℝ} (ha : 0 ≤ a) (hα : 0 ≤ α) (s D₀ d₀ z q : ℕ) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let P := precision a (m i) (D i)
      let M := ⌈(m i:ℝ)*R^α⌉₊
      let bits := ⌈P*R^(α+2+3+3)⌉₊
      ∀ p h r w t : ℕ, p ≤ M → h ≤ M → r ≤ M → w ≤ ⌈R^2⌉₊ → t ≤ ⌈R⌉₊^2 →
        (2*(massBits s (D₀+d₀*(M+1)+1+1+M*z) M p h q r w:ℝ)+2)*(t:ℝ) +
          3*((7*P/4+1)/3) ≤ (bits:ℝ) := by
  filter_upwards [paper_mass_scale scale ha hα (show 0 ≤ (2:ℝ) by norm_num) s D₀ d₀ z q,
    scale.m_top.eventually (eventually_ge_atTop 1),scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 20)] with i hmass hm hd hr
  intro R P M bits p h r w t hp hh hu hw ht
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
    (Real.one_le_rpow (by exact_mod_cast hd) (by positivity))
  have hR : 20 ≤ R := hr
  refine orbit_register_precision hP hR hα ht ?_
  have hw' : w ≤ ⌈R^(2:ℝ)⌉₊ := by rwa [Real.rpow_two]
  exact add_le_add (mul_le_mul_of_nonneg_left (hmass p h r w hp hh hu hw') (by norm_num : (0:ℝ) ≤ 2)) le_rfl

end Q484.MovingCompare

