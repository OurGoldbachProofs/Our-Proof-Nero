import Q484.FourierCut.GridLift

namespace Q484.FourierCut
open Filter

set_option maxHeartbeats 1200000

theorem family_power_scale {d : ℕ} {f : ℝ → (Fin d → ℝ) → ℝ}
    (hcount : ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (N : ℕ) (R η : ℝ), 0 < N → 1 ≤ R →
      η ≤ (R ^ c)⁻¹ → 1 / (N : ℝ) ≤ η →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (G : Type) (e : G ≃ (Fin d → Fin N)) (s : Finset G),
        (∀ i ∈ s, f t (fun k => (e i k).val / (N : ℝ)) ≤ η) →
        s.card ≤ ⌊K * (R ^ (41 : ℝ))⁻¹ * (N : ℝ)^d⌋₊) :
    ∃ eps : ℝ, 0 < eps ∧ ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((Finset.univ.filter (fun x : Fin d → Fin N =>
        f t (gridPoint x) ≤ 1 / (N : ℝ))).card : ℝ) ≤
          (N : ℝ)^(-eps) * Fintype.card (Fin d → Fin N) := by
  obtain ⟨c,K,hc,hK,hcount⟩ := hcount
  have hp : 0 < 1 / c := by positivity
  refine ⟨1 / c, hp, ?_⟩
  have ht : Tendsto (fun N : ℕ => (N : ℝ)^(1 / c)) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop K)] with N hn hr hk
  intro t ht'
  let R := (N : ℝ)^(1 / c)
  have hR : 0 < R := by positivity
  have he : 1 / (N : ℝ) ≤ (R ^ c)⁻¹ := by
    unfold R
    rw [← Real.rpow_mul (Nat.cast_nonneg N), one_div c, inv_mul_cancel₀ hc.ne', Real.rpow_one]
    exact le_of_eq (one_div _)
  let s := Finset.univ.filter (fun x : Fin d → Fin N => f t (gridPoint x) ≤ 1 / (N : ℝ))
  have hrow := hcount N R _ hn hr he le_rfl t ht' (Fin d → Fin N) (Equiv.refl _) s
    (fun x hx => (Finset.mem_filter.mp hx).2)
  rw [show (41:ℝ) = ((41:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hrow
  have hle := (Nat.le_floor_iff (by positivity : 0 ≤ K * (R^41)⁻¹ * (N : ℝ)^d)).mp hrow
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
    Real.rpow_neg (Nat.cast_nonneg N)]
  refine hle.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hk40 : K ≤ R^40 := (show K ≤ R from hk).trans (by
    simpa only [pow_one] using (pow_le_pow_right₀ (show 1 ≤ R from hr) (by decide : 1 ≤ (40:ℕ))))
  calc
    _ ≤ R^40 * (R^41)⁻¹ := mul_le_mul_of_nonneg_right hk40 (by positivity)
    _ = R⁻¹ := by field_simp

end Q484.FourierCut
