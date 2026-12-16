import Q484.MovingCompare.OrbitFourierBounds
import Q484.FourierCut.NodeJetMass

namespace Q484.FourierCut
open Q484.Scales Q484.MovingCompare Filter
set_option maxHeartbeats 1400000 in
theorem eventual_node_grid_bounds_precise {m D : ℕ → ℕ} (scale : PaperScale m D)
    (e : ℕ) (d k d₀ : ℕ) {a T : ℝ} (hd : k+75 ≤ d₀) (ha : 0 ≤ a)
    {U : ℝ} (hU : 0 ≤ U) (hT : U ≤ T) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let P := precision a (m i) (D i)
      let P₀ := P
      let H := ⌈P₀*R^((d₀+6:ℕ):ℝ)⌉₊
      let s := ((d₀+6:ℕ):ℝ)+1
      let q := ⌈P*R^(s+T+(k:ℝ)+70)⌉₊
      ∀ t L J : ℕ, t ≤ ⌈R⌉₊^2 → L ≤ m i^2 → J ≤ m i*⌈R⌉₊^(k+65)+1 →
        let mass := (2*(m i:ℝ)^2+1)^d*(2:ℝ)^H
        let B := mass*(1+(m i:ℝ)^e*L)^J
        mass^t ≤ (2:ℝ)^(P*R^((d₀+10:ℕ):ℝ)) ∧
        (t:ℝ)*(1/2:ℝ)^q*(B+(1/2:ℝ)^q)^(t-1) ≤ (2:ℝ)^(-3*P*R^U) := by
  have hd' : (k:ℝ)+75 ≤ (d₀:ℝ) := by exact_mod_cast hd
  let α := (d₀:ℝ)+2
  have hα : (k:ℝ)+75 ≤ α := by unfold α; linarith
  have hα₀ : 0 ≤ α := by unfold α; positivity
  filter_upwards [eventual_node_jet_mass scale e d k hα ha,
    scale.m_top.eventually (eventually_ge_atTop 1),scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 20)] with i hjet hm hdD hr
  intro R P P₀ H s q t L J ht hL hJ mass B
  have hm' : (1:ℝ) ≤ m i := by exact_mod_cast hm
  have hP : (m i:ℝ) ≤ P := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (by exact_mod_cast hdD) (by positivity))
  have hR : 20 ≤ R := hr
  have hR₁ : 1 ≤ R := by linarith
  have hR₀ : 0 < R := by linarith
  have hP1 : 1 ≤ P := hm'.trans hP
  have hj := hjet L J hL hJ
  have hH : (H:ℝ) ≤ P*R^(α+2+3) := by
    unfold H P₀
    have h₁ := one_le_mul_of_one_le_of_one_le hP1
      (Real.one_le_rpow hR₁ (by positivity : (0:ℝ) ≤ ((d₀+6:ℕ):ℝ)))
    refine (Nat.ceil_lt_add_one (zero_le_one.trans h₁)).le.trans ?_
    rw [show α+2+3 = ((d₀+6:ℕ):ℝ)+1 by unfold α; push_cast; ring,
      Real.rpow_add_one hR₀.ne', ← mul_assoc]
    linarith only [h₁,mul_le_mul_of_nonneg_left hR (zero_le_one.trans h₁)]
  have hm₀ : 0 ≤ mass := by unfold mass; positivity
  have hmb : mass ≤ B := le_mul_of_one_le_right hm₀
    (one_le_pow₀ (by simp only [le_add_iff_nonneg_right]; positivity))
  have hB : B ≤ (2:ℝ)^(2*(P*R^(α+2+3))) := by
    unfold B mass
    rw [two_mul (P*R^(α+2+3)),Real.rpow_add (by norm_num : (0:ℝ)<2),mul_right_comm]
    exact mul_le_mul hj (by
      rw [← Real.rpow_natCast (2:ℝ) H]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hH) (by positivity) (by positivity)
  have hP₀ := zero_le_one.trans (hm'.trans hP)
  have hPU : P ≤ 2*P*R^U := (show P ≤ 2*P by linarith only [hP₀]).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hR₁ hU))
  obtain ⟨hmass,herr⟩ := orbit_fourier_bounds hP1 hPU hR hα₀ ht hm₀ hmb hB
  rw [show α+2+3+3 = ((d₀+10:ℕ):ℝ) by unfold α; push_cast; ring] at hmass
  have htol : (2:ℝ)^(-(7/4:ℝ)*(2*P*R^U))/2 ≤ (2:ℝ)^(-3*P*R^U) := by
    refine (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [show 0 ≤ P*R^U by positivity])
  refine ⟨hmass, le_trans ?_ (herr.trans htol)⟩
  have hq : ⌈(2*P*R^U)*R^(α+2+3+3)⌉₊ ≤ q := by
    apply Nat.ceil_mono
    calc
      _ = P*(R^(U+(α+2+3+3))*2) := by rw [Real.rpow_add hR₀ U (α+2+3+3)]; ring
      _ ≤ P*(R^(U+(α+2+3+3))*R) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hP₀
      _ ≤ P*R^(s+T+(k:ℝ)+70) := by
        rw [← Real.rpow_add_one hR₀.ne']
        apply mul_le_mul_of_nonneg_left _ hP₀
        apply Real.rpow_le_rpow_of_exponent_le hR₁
        unfold α s
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k]
  have hε := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hq
  have hB₀ := hm₀.trans hmb
  exact mul_le_mul (mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hε) _) (by positivity) (by positivity)

set_option maxHeartbeats 1400000 in
theorem eventual_node_grid_bounds {m D : ℕ → ℕ} (scale : PaperScale m D)
    (e : ℕ) (d k d₀ : ℕ) {a T : ℝ} (hd : k+75 ≤ d₀) (ha : 0 ≤ a)
    (hT : 0 ≤ T) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let P := precision a (m i) (D i)
      let P₀ := P
      let H := ⌈P₀*R^((d₀+6:ℕ):ℝ)⌉₊
      let s := ((d₀+6:ℕ):ℝ)+1
      let q := ⌈P*R^(s+T+(k:ℝ)+70)⌉₊
      ∀ t L J : ℕ, t ≤ ⌈R⌉₊^2 → L ≤ m i^2 → J ≤ m i*⌈R⌉₊^(k+65)+1 →
        let mass := (2*(m i:ℝ)^2+1)^d*(2:ℝ)^H
        let B := mass*(1+(m i:ℝ)^e*L)^J
        mass^t ≤ (2:ℝ)^(P*R^((d₀+10:ℕ):ℝ)) ∧
        (t:ℝ)*(1/2:ℝ)^q*(B+(1/2:ℝ)^q)^(t-1) ≤ (2:ℝ)^(-3*P) := by
  simpa only [Real.rpow_zero, mul_one] using
    eventual_node_grid_bounds_precise scale e d k d₀ hd ha (le_refl (0:ℝ)) hT

end Q484.FourierCut

