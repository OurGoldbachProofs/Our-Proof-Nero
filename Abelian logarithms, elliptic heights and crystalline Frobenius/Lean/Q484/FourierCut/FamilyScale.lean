import Q484.FourierCut.GridLift
import Q484.Scales.Paper

namespace Q484.FourierCut
open Filter Q484.Scales

set_option maxHeartbeats 1200000

private theorem family_small_power {m D : ℕ → ℕ} (h : PaperScale m D) (b : ℕ) :
    ∀ᶠ i in atTop, smoothR (m i)^b ≤ (m i : ℝ) := by
  filter_upwards [((h.R_D (b : ℝ) zero_lt_one).trans
    (h.D_m 1 zero_lt_one)).def zero_lt_one] with i hi
  have hr := smoothR_pos (m i)
  simpa only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ smoothR (m i)^b),
    Nat.abs_cast, one_mul] using hi

theorem family_scale {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {d : ℕ} {f : ℝ → (Fin d → ℝ) → ℝ}
    (hcount : ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (N : ℕ) (R η : ℝ), 0 < N → 1 ≤ R →
      η ≤ (R ^ c)⁻¹ → 1 / (N : ℝ) ≤ η →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (G : Type) (e : G ≃ (Fin d → Fin N)) (s : Finset G),
        (∀ i ∈ s, f t (fun k => (e i k).val / (N : ℝ)) ≤ η) →
        s.card ≤ ⌊K * (R ^ (41 : ℝ))⁻¹ * (N : ℝ)^d⌋₊) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ j in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let N := m j ^ k
      (Finset.univ.filter (fun x : Fin d → Fin N =>
        f t (gridPoint x) ≤ 8 * (smoothR (m j)^b)⁻¹)).card * ⌊smoothR (m j)⌋₊^40 ≤
          Fintype.card (Fin d → Fin N) := by
  obtain ⟨c,K,hc,hK,hcount⟩ := hcount
  have ht : Tendsto (fun i => smoothR (m i)) atTop atTop := smooth_top.comp h.m_top
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (c+1))] with b hb
  filter_upwards [family_small_power h b, ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop K), h.m_top.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop 8)] with i hi hr hkr hm h8
  let N := m i ^ k
  let R := smoothR (m i)
  have hp : 0 < R := smoothR_pos _
  have hn : 0 < N := pow_pos hm _
  have hmesh : 1 / (N : ℝ) ≤ (R^b)⁻¹ := by
    rw [← one_div (R^b)]
    exact one_div_le_one_div_of_le (by positivity)
      (hi.trans (Nat.cast_le.mpr (Nat.le_self_pow hk.ne' _)))
  have he : 8 * (R^b)⁻¹ ≤ (R^c)⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ ≤ R * R^c := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = R^(c+1) := by rw [Real.rpow_add_one hp.ne', mul_comm]
      _ ≤ R^b := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hr hb
  intro t ht'
  let s := Finset.univ.filter (fun x : Fin d → Fin N => f t (gridPoint x) ≤ 8 * (R^b)⁻¹)
  have hrow := hcount N R _ hn hr he (hmesh.trans
    (le_mul_of_one_le_left (by positivity) (by norm_num)))
    t ht' (Fin d → Fin N) (Equiv.refl _) s (fun x hx => (Finset.mem_filter.mp hx).2)
  rw [show (41:ℝ) = ((41:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hrow
  have hle := (Nat.le_floor_iff (by positivity : 0 ≤ K * (R^41)⁻¹ * (N : ℝ)^d)).mp hrow
  have hfinal : (s.card : ℝ) * (⌊R⌋₊:ℝ)^40 ≤ (N:ℝ)^d := by
    calc
      _ ≤ K * (R^41)⁻¹ * (N:ℝ)^d * R^40 :=
        mul_le_mul hle (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hp.le) _)
          (by positivity) (by positivity)
      _ = (K / R) * (N:ℝ)^d := by field_simp
      _ ≤ 1 * (N:ℝ)^d := mul_le_mul_of_nonneg_right ((div_le_one hp).mpr hkr) (by positivity)
      _ = _ := one_mul _
  change s.card * ⌊R⌋₊^40 ≤ Fintype.card (Fin d → Fin N)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact_mod_cast hfinal

end Q484.FourierCut

