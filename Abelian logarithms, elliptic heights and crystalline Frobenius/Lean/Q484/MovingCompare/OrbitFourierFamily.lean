import Q484.MovingCompare.OrbitFourierBounds
import Q484.MovingCompare.OrbitJetMass
import Q484.FourierCut.MassScale

namespace Q484.MovingCompare
open Q484.FourierCut Q484.Scales Filter
set_option maxHeartbeats 1000000 in
theorem eventual_orbit_fourier_bounds {m D : ℕ → ℕ} (scale : PaperScale m D)
    {K : ℝ} (hK : 0 ≤ K) (d k : ℕ) {α a : ℝ} (hα : (k:ℝ)+75 ≤ α) (ha : 0 ≤ a)
    (s D₀ d₀ z q : ℕ) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let P := precision a (m i) (D i)
      let M := ⌈(m i:ℝ)*R^α⌉₊
      let bits := ⌈P*R^(α+2+3+3)⌉₊
      ∀ p h r w t L J : ℕ, p ≤ M → h ≤ M → r ≤ M → w ≤ ⌈R^2⌉₊ → t ≤ ⌈R⌉₊^2 →
        L ≤ m i^2 → J ≤ m i*⌈R⌉₊^(k+65)+1 →
        let H := massBits s (D₀+d₀*(M+1)+1+1+M*z) M p h q r w
        let mass := (2*(m i:ℝ)^2+1)^d*(2:ℝ)^H
        let B := mass*(1+K*L)^J
        mass^t ≤ (2:ℝ)^((m i:ℝ)*R^(α+2+3+3)) ∧
        (t:ℝ)*(1/2:ℝ)^bits*(B+(1/2:ℝ)^bits)^(t-1) ≤ (2:ℝ)^(-(7/4:ℝ)*P)/2 := by
  have hα₀ : 0 ≤ α := by linarith [Nat.cast_nonneg (α := ℝ) k]
  filter_upwards [paper_mass_scale scale (le_refl (0:ℝ)) hα₀ (show 0 ≤ (2:ℝ) by norm_num) s D₀ d₀ z q,
    eventual_orbit_jet_mass scale hK d k hα (le_refl (0:ℝ)),
    scale.m_top.eventually (eventually_ge_atTop 1),scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 20)] with i hmass hjet hm hd hr
  intro R P M bits p h r w t L J hp hh hu hw ht hL hJ H mass B
  have hm' : (1:ℝ) ≤ m i := by exact_mod_cast hm
  have hP : (m i:ℝ) ≤ P := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (by exact_mod_cast hd) (by positivity))
  have hR : 20 ≤ R := hr
  have hw' : w ≤ ⌈R^(2:ℝ)⌉₊ := by rwa [Real.rpow_two]
  have hH := hmass p h r w hp hh hu hw'
  have hj := hjet L J hL hJ
  have he : precision 0 (m i) (D i) = m i := by simp [precision]
  rw [he] at hH hj
  have hm₀ : 0 ≤ mass := by unfold mass; positivity
  refine orbit_fourier_bounds (B := B) hm' hP hR hα₀ ht hm₀
    (le_mul_of_one_le_right hm₀ (one_le_pow₀ (by simp only [le_add_iff_nonneg_right]; positivity))) ?_
  unfold B mass
  rw [two_mul ((m i:ℝ)*R^(α+2+3)),Real.rpow_add (by norm_num : (0:ℝ)<2),mul_right_comm]
  exact mul_le_mul hj (by
    rw [← Real.rpow_natCast (2:ℝ) H]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hH) (by positivity) (by positivity)

end Q484.MovingCompare

