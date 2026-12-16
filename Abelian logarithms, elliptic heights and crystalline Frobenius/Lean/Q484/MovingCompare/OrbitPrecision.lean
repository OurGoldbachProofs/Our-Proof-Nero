import Q484.MovingCompare.OrbitTowerSize

namespace Q484.MovingCompare

theorem orbit_tower_precision {p R : ℝ} (hp : 1 ≤ p) (hr : 3 ≤ R) :
    (2:ℝ)^(-(p*R)) ≤ (2:ℝ)^(-3*p) ∧
    (2:ℝ)^(-3*p) ≤ (2:ℝ)^(-(7/4:ℝ)*p)/2 ∧
    (2:ℝ)^(-3*((7*p/4+1)/3)) = (2:ℝ)^(-(7/4:ℝ)*p)/2 := by
  have he : (2:ℝ)^(-3*((7*p/4+1)/3)) = (2:ℝ)^(-(7/4:ℝ)*p)/2 := by
    rw [show -3*((7*p/4+1)/3) = -(7/4:ℝ)*p + (-1) by ring,
      Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) (1:ℝ),
      Real.rpow_one, div_eq_mul_inv _ (2:ℝ)]
  refine ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_, ?_, he⟩
  · linarith only [mul_le_mul_of_nonneg_left hr (zero_le_one.trans hp)]
  · rw [← he]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- The order of the Fourier approximation may be chosen after the polynomial. -/
theorem orbit_fourier_precision {p loss : ℝ} {q : ℕ}
    (hq : 4*loss + 7*p + 7 ≤ (q:ℝ)) :
    loss + 3*((7*p/4+1)/3) ≤ ((q / 4 : ℕ) : ℝ) := by
  have h : q ≤ 4*(q/4)+3 := by omega
  have h' : (q:ℝ) ≤ 4*((q/4:ℕ):ℝ)+3 := by exact_mod_cast h
  linarith

theorem orbit_principal_order_insufficient {p loss x : ℝ} (hp : 1 ≤ p)
    (hloss : 0 ≤ loss) (hx : x ≤ p) (hx₀ : 0 ≤ x) :
    ¬ loss + 3*((7*p/4+1)/3) ≤ ((⌈x⌉₊ / 4 : ℕ) : ℝ) := by
  have h : 4*(⌈x⌉₊ / 4) ≤ ⌈x⌉₊ := by omega
  have h' : 4*((⌈x⌉₊ / 4:ℕ):ℝ) ≤ (⌈x⌉₊:ℝ) := by exact_mod_cast h
  linarith only [h', Nat.ceil_lt_add_one hx₀, hp, hloss, hx]

end Q484.MovingCompare

