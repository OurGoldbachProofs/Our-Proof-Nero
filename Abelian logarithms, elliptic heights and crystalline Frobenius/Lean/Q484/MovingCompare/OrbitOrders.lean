import Q484.MovingCompare.OrbitPrecision
import Q484.MovingCompare.OrbitTowerLimits

namespace Q484.MovingCompare
open Q484.Scales Filter

theorem orbit_fourier_order {p R b loss : ℝ} (hp : 1 ≤ p) (hr : 18 ≤ R)
    (hb : 0 ≤ b) (h : loss ≤ p*R^b) :
    loss + 3*((7*p/4+1)/3) ≤ ((⌈p*R^(b+1)⌉₊ / 4 : ℕ) : ℝ) := by
  apply orbit_fourier_precision
  refine le_trans ?_ (Nat.le_ceil _)
  rw [Real.rpow_add (by linarith : 0 < R),Real.rpow_one,← mul_assoc]
  have h' : p ≤ p*R^b := le_mul_of_one_le_right (by linarith)
    (Real.one_le_rpow (by linarith) hb)
  linarith only [hp,h,h',mul_le_mul_of_nonneg_left hr (zero_le_one.trans (hp.trans h'))]

theorem eventual_orbit_distinct_orders {m D : ℕ → ℕ} (scale : PaperScale m D)
    (k C : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop,
      let p := precision a (m i) (D i)
      let R := smoothR (m i)
      ∀ loss : ℝ, 0 ≤ loss →
        (¬ loss + 3*((7*p/4+1)/3) ≤ ((⌈precision 0 (m i) (D i)*R^(C:ℝ)⌉₊ / 4 : ℕ) : ℝ)) ∧
        ∀ b : ℝ, 0 ≤ b → loss ≤ p*R^b →
          loss + 3*((7*p/4+1)/3) ≤ ((⌈p*R^(b+1)⌉₊ / 4 : ℕ) : ℝ) := by
  filter_upwards [eventual_orbit_tower_limits scale k C ha,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 18)] with i h hr
  intro p R loss hl
  obtain ⟨hm,_,hw,_,_⟩ := h
  have hr' : 18 ≤ R := hr
  have hR : 1 ≤ R := by linarith
  have hm' : (1:ℝ) ≤ m i := by exact_mod_cast (by omega : 1 ≤ m i)
  have hu := one_le_mul_of_one_le_of_one_le hm'
    (Real.one_le_rpow hR (by positivity : (0:ℝ) ≤ ((C+135:ℕ):ℝ)))
  change 16*((m i:ℝ)*R^((C+135:ℕ):ℝ)) ≤ p at hw
  have hp : 1 ≤ p := by linarith only [hu,hw]
  refine ⟨orbit_principal_order_insufficient hp hl ?_ ?_,
    fun _ hb hL => orbit_fourier_order hp hr' hb hL⟩
  · simp only [precision,mul_zero,Real.rpow_zero,mul_one]
    have he : (C:ℝ) ≤ ((C+135:ℕ):ℝ) := by exact_mod_cast (by omega : C ≤ C+135)
    have hmono := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR he)
      (Nat.cast_nonneg (α := ℝ) (m i))
    unfold p at hw
    linarith only [hmono,hu,hw]
  · have : 0 < R := by linarith
    unfold precision
    positivity

end Q484.MovingCompare
