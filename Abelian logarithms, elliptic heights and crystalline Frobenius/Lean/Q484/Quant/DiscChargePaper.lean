import Q484.Quant.DiscCharge

namespace Q484.Quant
open Filter Q484.Scales

/-- Section 5.2 with the rounded trace length and actual receiving-place
normalization. The auxiliary degree may be rounded up from the real scale. -/
theorem discChargePaper {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (C : ℕ) (c : ℝ) {a θ : ℝ} (ha : 0 < a) (ht : 0 < θ)
    (p : ℕ) [Fact p.Prime] :
    ∀ᶠ i in atTop, ∀ (depth : ℕ) (D₀ P : ℝ),
      depth ≤ C * auxU k (m i) → 0 ≤ D₀ → D₀ ≤ D i →
      precision ((1 + θ/2)*a/2) (m i) (D i) ≤ P →
      ∀ {V F : Type} [Field F] (K : V → Type) [∀ v, NormedField (K v)]
        [∀ v, NormedAlgebra ℚ_[p] (K v)] (embed : ∀ v, F →+* K v) (ξ : F)
        (major : V → ℝ), (∀ v, 1 ≤ major v) →
        (∀ v, major v ≤ (2 : ℝ) ^ ((m i : ℝ) * smoothR (m i)^c)) →
        (∀ v, ‖embed v ξ‖ ≤ (2 : ℝ)^(P/3)) →
        let q := ⌈(m i : ℝ) * D₀ ^ (θ*a/2)⌉₊
        let copies := auxU k (m i) ^ 100
        ∃ charge : V → ℝ,
          (∀ v, ‖embed v ξ‖ * (major v ^ (depth+1) * (major v ^ (depth+1)) ^ copies)
            ≤ (2 : ℝ) ^ charge v) ∧
          (∀ v, charge v + q ≤ 30 * P) ∧
          (∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖embed v ((2 : F) ^ q)‖) := by
  have ha' : 0 < (1 + θ/2)*a/2 := by positivity
  filter_upwards [discDepth h hk C, discCharge_eventually h k c ha' p,
    h.m_top.eventually (eventually_ge_atTop 1), h.D_top.eventually (eventually_ge_atTop 1)]
    with i hdepth hc hm hD
  intro depth D₀ P hd hd0 hd1 hP V F _ K _ _ embed ξ major hB hb hξ q copies
  have hq : (q : ℝ) ≤ 2 * P := by
    have hle := discTraceLength hm hD ha' (b := θ*a/2) (by linarith)
    refine le_trans ?_ (hle.trans (mul_le_mul_of_nonneg_left hP (by norm_num)))
    apply Nat.cast_le.mpr
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd0 hd1
      (by positivity)) (Nat.cast_nonneg _))
  refine hc depth copies q P (hdepth _ hd) rfl hP hq K embed ξ major hB hb ?_
  intro v
  have hp : 0 ≤ P := le_trans (by unfold precision; positivity) hP
  exact (hξ v).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

end Q484.Quant
