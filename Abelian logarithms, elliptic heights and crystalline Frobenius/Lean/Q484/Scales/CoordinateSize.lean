import Q484.Scales.CriterionBudget
import Q484.Smooth.MultiJet

namespace Q484.Scales
open Q484.Smooth Filter
open scoped Classical

theorem coordinate_jet_bound (d J : ℕ) : Fintype.card (JetIndex d J) ≤ J^d := by
  let f : JetIndex d J → Fin d → Fin J := fun x i =>
    ⟨x.val i, lt_of_le_of_lt (Finset.single_le_sum
      (f := x.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) x.property⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))
  simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective f hf

theorem coordinate_half {k : ℕ} (hk : 0 < k) (e : ℕ) :
    ∀ᶠ m in atTop, m^e ≤ 2^(auxU k m / 2) := by
  filter_upwards [eventually_ge_atTop 2, grid_size hk (e*2+1)] with m hm h
  have hh : (m^e)^2 * 2 ≤ (2^(auxU k m / 2))^2 * 2 := by
    rw [← pow_mul, ← pow_mul]
    refine (Nat.mul_le_mul_left _ hm).trans ?_
    rw [← pow_succ, ← pow_succ]
    exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
  by_contra! hgt
  rw [sq, sq] at hh
  exact (not_lt_of_ge hh) (Nat.mul_lt_mul_of_pos_right
    ((Nat.mul_le_mul_left _ hgt.le).trans_lt
      (Nat.mul_lt_mul_of_pos_right hgt (Nat.zero_lt_of_lt hgt))) (by decide))

theorem coordinate_size {σ : Type} [Fintype σ] [DecidableEq σ]
    (full : Finset σ) {k : ℕ} (hk : 0 < k) (c : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ {X Λ W : Type} [Fintype X] [Fintype Λ] [Fintype W]
      {H N J m₂ : ℕ},
      ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J) ≃ Fin H) →
      (X ≃ Fin H × (↥full → Fin m₂ × Λ)) →
      m₂ = m → N = m^k → Fintype.card Λ ≤ m^c → J ≤ m^2 → Fintype.card W ≤ m^c →
      Fintype.card X ≤ 2^(auxU k m / 2) := by
  filter_upwards [coordinate_half hk (k*k + (c + 2*(fullᶜ).card) + (1+c)*full.card)]
    with m hm
  intro X Λ W _ _ _ H N J m₂ idx e₁ h₂ hN hΛ hJ hW
  subst m₂
  subst N
  refine le_trans ?_ hm
  rw [Fintype.card_congr e₁, Fintype.card_prod, ← Fintype.card_congr idx]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    pow_add, pow_mul, pow_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.mul_le_mul hW
    ((coordinate_jet_bound _ _).trans (Nat.pow_le_pow_left hJ _))))
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hΛ) _)

theorem coordinate_half_varying {k : ℕ} (hk : 0 < k) (c : ℕ) :
    ∀ᶠ m : ℕ in atTop, m^(c*(1+⌈(X m)^3⌉₊)^k) ≤ 2^(auxU k m / 2) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    ht.eventually (eventually_ge_atTop ((2 * (c : ℝ) + 3) * Real.log 2))] with m hm h
  have hx : 2 * (c : ℝ) + 3 ≤ X m := (le_div_iff₀ h₂).mpr h
  have hx3 : 3 ≤ X m := by linarith [Nat.cast_nonneg (α := ℝ) c]
  have hx1 : 1 ≤ X m := by linarith
  have hx0 : 0 ≤ X m := by linarith
  have hxpow : 1 ≤ (X m)^3 := one_le_pow₀ hx1
  have hb : ((1 + ⌈(X m)^3⌉₊ : ℕ) : ℝ) ≤ (X m)^4 := by
    rw [Nat.cast_add, Nat.cast_one, show (X m)^4 = (X m)^3 * X m by ring]
    nlinarith [Nat.ceil_lt_add_one (zero_le_one.trans hxpow)]
  let E := c*(1+⌈(X m)^3⌉₊)^k
  have he : ((E*2+1 : ℕ) : ℝ) ≤ (X m)^(4*k+1) := by
    have hu := pow_le_pow_left₀ (by positivity) hb k
    have hv : 1 ≤ ((X m)^4)^k := one_le_pow₀ (one_le_pow₀ hx1)
    rw [pow_succ, pow_mul]
    unfold E
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    linarith only [hv, mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) c),
      mul_le_mul_of_nonneg_left hx (zero_le_one.trans hv)]
  have hxu : ((E*2+1 : ℕ) : ℝ) * X m ≤ (auxU k m : ℝ) := by
    refine (mul_le_mul_of_nonneg_right he hx0).trans ?_
    rw [← pow_succ]
    exact (pow_le_pow_right₀ hx1 (show 4*k+1+1 ≤ 10*k by omega)).trans (Nat.le_ceil _)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlog : Real.log ((m : ℝ)^(E*2+1)) ≤ Real.log ((2 : ℝ)^(auxU k m)) := by
    rw [Real.log_pow, Real.log_pow]
    unfold X Real.logb at hxu
    rw [← mul_div_assoc] at hxu
    exact (div_le_iff₀ h₂).mp hxu
  have hpow := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by positivity), Real.exp_log (by positivity)] at hpow
  have hp : m^(E*2+1) ≤ 2^auxU k m := by exact_mod_cast hpow
  have hh : (m^E)^2 * 2 ≤ (2^(auxU k m / 2))^2 * 2 := by
    rw [← pow_mul, ← pow_mul]
    refine (Nat.mul_le_mul_left _ hm).trans ?_
    rw [← pow_succ, ← pow_succ]
    exact hp.trans (Nat.pow_le_pow_right (by decide) (by omega))
  change m^E ≤ _
  by_contra! hgt
  rw [sq, sq] at hh
  exact (not_lt_of_ge hh) (Nat.mul_lt_mul_of_pos_right
    ((Nat.mul_le_mul_left _ hgt.le).trans_lt
      (Nat.mul_lt_mul_of_pos_right hgt (Nat.zero_lt_of_lt hgt))) (by decide))

theorem coordinate_size_varying {k : ℕ} (hk : 0 < k) (c : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ {σ Y Λ W : Type} [Fintype σ] [DecidableEq σ]
      [Fintype Y] [Fintype Λ] [Fintype W] (full : Finset σ) {H N J m₂ : ℕ},
      ((Fin k → Fin N) × (W × JetIndex (fullᶜ).card J) ≃ Fin H) →
      (Y ≃ Fin H × (↥full → Fin m₂ × Λ)) →
      m₂ = m → N = m^k → Fintype.card Λ ≤ m^c → J ≤ m^2 →
      full.card ≤ (1+⌈(X m)^3⌉₊)^k → (fullᶜ).card ≤ (1+⌈(X m)^3⌉₊)^k →
      Fintype.card W ≤ m^(c*(1+⌈(X m)^3⌉₊)^k) →
      Fintype.card Y ≤ 2^(auxU k m / 2) := by
  filter_upwards [eventually_ge_atTop 1, coordinate_half_varying hk (k*k+c+2+(1+c))]
    with m hm h
  intro σ Y Λ W _ _ _ _ _ full H N J m₂ idx e₁ h₂ hN hΛ hJ hf hp hW
  subst m₂
  subst N
  let L := (1+⌈(X m)^3⌉₊)^k
  have hL : 1 ≤ L := one_le_pow₀ (by omega)
  have he : k*k + (c*L + 2*(fullᶜ).card) + (1+c)*full.card ≤
      (k*k+c+2+(1+c))*L := by
    have h₁ := Nat.mul_le_mul_left (k*k) hL
    have h₂ := Nat.mul_le_mul_left (1+c) (show full.card ≤ L from hf)
    have h₃ : (fullᶜ).card ≤ L := hp
    simp only [add_mul, one_mul, mul_one] at h₁ h₂ ⊢
    omega
  refine le_trans ?_ ((Nat.pow_le_pow_right hm he).trans h)
  rw [Fintype.card_congr e₁, Fintype.card_prod, ← Fintype.card_congr idx]
  rw [pow_add, pow_add m (k*k), pow_add m (c*L), pow_mul m k,
    pow_mul m 2, pow_mul m (1+c), pow_add m 1, pow_one]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.mul_le_mul hW
    ((coordinate_jet_bound _ _).trans (Nat.pow_le_pow_left hJ _))))
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hΛ) _)

end Q484.Scales
