import Q484.Quant.SmallResidual
import Q484.Scales.Paper

namespace Q484.Quant
open Filter Q484.Scales

theorem discNormTwo (p : ℕ) [hp : Fact p.Prime] (K : Type*)
    [NormedField K] [NormedAlgebra ℚ_[p] K] : (2 : ℝ)⁻¹ ≤ ‖(2 : K)‖ := by
  have hf : FiniteMultiplicity p 2 :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.out.ne_one, by decide⟩
  have hd : p ^ multiplicity p 2 ∣ 2 := hf.pow_dvd_iff_le_multiplicity.mpr le_rfl
  have h : (p : ℝ) ^ multiplicity p 2 ≤ 2 := by
    exact_mod_cast Nat.le_of_dvd (by decide : 0 < 2) hd
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hn : ((2 : ℕ) : ℚ_[p]) ≠ 0 := by norm_num
  rw [← Nat.cast_ofNat (R := K) (n := 2), ← map_natCast (algebraMap ℚ_[p] K) 2,
    norm_algebraMap', Padic.norm_eq_zpow_neg_valuation hn, Padic.valuation_natCast,
    zpow_neg, zpow_natCast]
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity) h

/-- The depth allowance absorbs every fixed multiple of U. -/
theorem discDepth {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k) (C : ℕ) :
    ∀ᶠ i in atTop, ∀ n : ℕ, n ≤ C * auxU k (m i) → n + 1 ≤ auxU k (m i) ^ 2 := by
  filter_upwards [((U_top hk).comp h.m_top).eventually (eventually_ge_atTop (C+1))]
    with i hi
  change C + 1 ≤ auxU k (m i) at hi
  intro n hn
  have hu : 1 ≤ auxU k (m i) := by omega
  rw [sq]
  refine le_trans ?_ (Nat.mul_le_mul_right _ hi)
  rw [Nat.add_mul, one_mul]
  omega

/-- The full tensor path at the paper's power U^100 has a uniform cost. -/
theorem discPathBits {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ) (c : ℝ)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop, ∀ n : ℕ, n + 1 ≤ auxU k (m i) ^ 2 →
      (m i : ℝ) * smoothR (m i) ^ c * ((n : ℝ) + 1) *
        (((auxU k (m i) ^ 100 : ℕ) : ℝ) + 1) ≤ precision a (m i) (D i) := by
  filter_upwards [(h.U_R k 102 (a := 1) one_pos).bound (by norm_num : (0 : ℝ) < 1),
    (h.R_D (c + 1) (show 0 < 2 * a by positivity)).bound (by norm_num : (0 : ℝ) < 1/2),
    h.m_top.eventually (U_pos k)] with i hu hr hi
  intro n hn
  have hs := smoothR_pos (m i)
  have hu1 : 1 ≤ (auxU k (m i) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
  have hu2 : (auxU k (m i) : ℝ) ^ (102 : ℕ) ≤ smoothR (m i) := by
    have he : (102 : ℝ) = ((102 : ℕ) : ℝ) := by norm_num
    rw [he, Real.rpow_natCast, Real.rpow_one] at hu
    simpa [Real.norm_eq_abs, abs_of_nonneg hs.le, abs_of_nonneg
      (show 0 ≤ (auxU k (m i) : ℝ)^102 by positivity)] using hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), Real.rpow_add hs, Real.rpow_one] at hr
  have h1 : (n : ℝ) + 1 ≤ (auxU k (m i) : ℝ)^2 := by exact_mod_cast hn
  have h2 : (auxU k (m i) : ℝ)^100 + 1 ≤ 2 * (auxU k (m i) : ℝ)^100 := by
    linarith [one_le_pow₀ (n := 100) hu1]
  rw [Nat.cast_pow, precision, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (m i))
  rw [← mul_assoc]
  calc
    _ ≤ smoothR (m i) ^ c * (auxU k (m i) : ℝ)^2 *
        (2 * (auxU k (m i) : ℝ)^100) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity) (by positivity)
    _ = 2 * (smoothR (m i)^c * (auxU k (m i) : ℝ)^102) := by
      rw [show (102 : ℕ) = 2 + 100 by decide, pow_add,
        mul_left_comm _ (2 : ℝ), mul_assoc (smoothR (m i)^c)]
    _ ≤ 2 * (smoothR (m i)^c * smoothR (m i)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu2 (by positivity)) (by norm_num)
    _ ≤ _ := by linarith

theorem discTraceLength {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D)
    {a b : ℝ} (ha : 0 < a) (hb : b ≤ 2*a) :
    (⌈(m : ℝ) * (D : ℝ)^b⌉₊ : ℝ) ≤ 2 * precision a m D := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hlo := one_le_mul_of_one_le_of_one_le h1
    (Real.one_le_rpow h2 (show 0 ≤ 2*a by positivity))
  have hhi := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2 hb)
    (Nat.cast_nonneg (α := ℝ) m)
  unfold precision
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ (m : ℝ) * (D : ℝ)^b)).le.trans
    (by linarith)

theorem discCharge_eventually {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ) (c : ℝ)
    {a : ℝ} (ha : 0 < a) (p : ℕ) [Fact p.Prime] :
    ∀ᶠ i in atTop, ∀ (depth copies q : ℕ) (P : ℝ),
      depth + 1 ≤ auxU k (m i) ^ 2 → copies = auxU k (m i) ^ 100 →
      precision a (m i) (D i) ≤ P → (q : ℝ) ≤ 2 * P →
      ∀ {V F : Type} [Field F] (K : V → Type) [∀ v, NormedField (K v)]
        [∀ v, NormedAlgebra ℚ_[p] (K v)] (embed : ∀ v, F →+* K v) (ξ : F)
        (major : V → ℝ), (∀ v, 1 ≤ major v) →
        (∀ v, major v ≤ (2 : ℝ) ^ ((m i : ℝ) * smoothR (m i)^c)) →
        (∀ v, ‖embed v ξ‖ ≤ (2 : ℝ)^P) →
        ∃ charge : V → ℝ,
          (∀ v, ‖embed v ξ‖ * (major v ^ (depth+1) * (major v ^ (depth+1)) ^ copies)
            ≤ (2 : ℝ) ^ charge v) ∧
          (∀ v, charge v + q ≤ 30 * P) ∧
          (∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖embed v ((2 : F) ^ q)‖) := by
  filter_upwards [discPathBits h k c ha] with i hi
  intro depth copies q P hd ht hP hq V F _ K _ _ embed ξ major hB hb hξ
  subst copies
  refine ⟨fun _ => 2 * P, ?_, ?_, fun v => small_two_norm (embed v) q (discNormTwo p _)⟩
  · intro v
    refine (small_path_cost depth _ (hξ v) (hb v) (zero_le_one.trans (hB v))).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [(hi depth hd).trans hP]
  · intro v
    have h0 : 0 ≤ P := le_trans (by unfold precision; positivity) hP
    linarith

end Q484.Quant

