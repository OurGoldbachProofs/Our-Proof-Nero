import Q484.Stopping.TargetPassiveScale
import Q484.Stopping.SelectedRank
import Q484.Upper.NodeSelectionScale
import Q484.Smooth.Principal

namespace Q484.CompareFull
open Q484.Stopping Q484.Scales Q484.Smooth Q484.Compression Q484.Upper Filter
open scoped Classical NumberField
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem jetCostLog {m d n N c T : ℕ} {R : ℝ}
    (hm : 1 ≤ (m:ℝ)) (hr : 1 ≤ R) (hl : 3 ≤ R * Real.log 2)
    (hd : (d:ℝ) ≤ R) (hn : (n:ℝ) ≤ R)
    (hN : (N:ℝ) ≤ Real.exp (R^2)) (hc : (c:ℝ) ≤ Real.exp (R^2))
    (ht : (T:ℝ) ≤ Real.exp (R^2)) (hT : (T:ℝ) ≤ (m:ℝ)*R^41)
    (hp : 0 < (N^d)^n*c^T*T.factorial) :
    Real.log (((N^d)^n*c^T*T.factorial : ℕ):ℝ) ≤ (m:ℝ)*R^45*Real.log 2 := by
  have hr₀ := zero_lt_one.trans_le hr
  have hfac : (T.factorial:ℝ) ≤ Real.exp (R^2)^T :=
    (show (T.factorial:ℝ) ≤ (T:ℝ)^T by exact_mod_cast Nat.factorial_le_pow T).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) ht _)
  apply (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hp)).mpr
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
  refine (mul_le_mul (mul_le_mul
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg _) hN d) n)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hc T) (by positivity) (by positivity))
    hfac (Nat.cast_nonneg _) (by positivity)).trans ?_
  simp only [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have hmn : (n:ℝ)*((d:ℝ)*R^2) ≤ (m:ℝ)*R^43 := by
    calc
      _ ≤ R*(R*R^2) := mul_le_mul hn (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
        (by positivity) hr₀.le
      _ = R^4 := by ring
      _ ≤ R^43 := pow_le_pow_right₀ hr (by decide)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hm
  have htt : (T:ℝ)*R^2 ≤ (m:ℝ)*R^43 :=
    (mul_le_mul_of_nonneg_right hT (sq_nonneg _)).trans (le_of_eq (by ring))
  calc
    _ ≤ (m:ℝ)*R^43*3 := by linarith only [hmn, htt]
    _ ≤ (m:ℝ)*R^43*(R * Real.log 2) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = (m:ℝ)*R^44*Real.log 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide)) (Nat.cast_nonneg _))
      (Real.log_pos (by norm_num)).le

/-- The ideal clearing every jet letter uses the full register group,
one power of the fixed denominator per degree, and a single factorial. -/
theorem jetCost {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d c₀ : ℕ} (hk : 2 ≤ k) (_hdim : 0 < d) (hc₀ : 0 < c₀) :
    ∀ᶠ i in atTop,
    let m := seq i
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J := ⌈(m:ℝ)*R^20⌉₊
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let T := J+full.card*(m-1)
    ∀ [NeZero N] [Nonempty β] {G K : Type} [Group G] [Fintype G] [Field K] [NumberField K]
      (q : Fin k × β → G → Fin d → ZMod N) (_hq : ∀ r, Function.Bijective (q r)),
      let E := Ideal.span {((Fintype.card (Fin k × β → G) * c₀ ^ T * T.factorial : ℕ) : 𝓞 K)}
      E ≠ ⊥ ∧ normalizedLogNorm E ≤ (m:ℝ)*R^45*Real.log 2 := by
  filter_upwards [target_passive_scale scale k d 1, target_rows_real scale (by omega : 0 < k),
    nodeSelectionScale scale (Fin 1) k (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1),
    scale.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 8),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (3/Real.log 2)),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (d:ℝ)),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (c₀:ℝ))]
    with i hs hn hf hm hr hl hd hc
  intro m N β R J P₁ full T nz nb G K _ _ _ _ q hq E
  have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  have hm₀ := zero_lt_one.trans_le hm₁
  have hR : 8 ≤ R := hr
  have hR₁ : 1 ≤ R := by linarith
  have hR₀ := zero_lt_one.trans_le hR₁
  have hlog : 3 ≤ R * Real.log 2 :=
    (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp hl
  have hf' : (Fintype.card (Fin k → β):ℝ) ≤ R := by
    have h := (Nat.cast_le (α:=ℝ)).mpr
      (Finset.card_le_univ (fullSelectionIndices (Fin k) (β × Fin 1)))
    rw [card_fullSelectionIndices,Fintype.card_prod,Fintype.card_fin 1,mul_one] at h
    rw [Fintype.card_fun]
    exact h.trans (by simpa only [Real.rpow_one] using hf.1)
  have hT : (T:ℝ) ≤ (m:ℝ)*R^41 := by
    have h₁ : 1 ≤ (m:ℝ)*R^40 := one_le_mul_of_one_le_of_one_le hm₁ (one_le_pow₀ hR₁)
    have h₂ : (J:ℝ) < (m:ℝ)*R^20+1 := Nat.ceil_lt_add_one (by positivity)
    have h₃ := mul_le_mul hf' (Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le m 1))
      (Nat.cast_nonneg _) hR₀.le
    have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR₁
      (by decide : 20 ≤ 40)) hm₀.le
    have h₅ := mul_le_mul_of_nonneg_left (le_self_pow₀ hR₁
      (by decide : (40:ℕ) ≠ 0)) hm₀.le
    simp only [T, full, collapsedFull, Finset.card_map, Finset.card_univ, Nat.cast_add, Nat.cast_mul]
    rw [pow_succ R 40,← mul_assoc]
    linarith only [h₁,h₂,h₃,h₄,h₅,mul_le_mul_of_nonneg_left hR
      (show 0 ≤ (m:ℝ)*R^40 by positivity)]
  let J' := m*⌈R⌉₊^(k+65)
  have ht : (T:ℝ) ≤ Real.exp (R^2) := by
    have hj : (m:ℝ)*R^41 ≤ (J':ℝ) := by
      unfold J'
      rw [Nat.cast_mul, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hR₁ (by omega : 41 ≤ k+65)).trans
        (pow_le_pow_left₀ hR₀.le (Nat.le_ceil R) _)) hm₀.le
    have hj' : (J':ℝ)+d+1+J' ≤ Real.exp (R^2) := hs.1
    exact (hT.trans hj).trans (by linarith [Nat.cast_nonneg (α:=ℝ) d, Nat.cast_nonneg (α := ℝ) J'])
  have hc' : (c₀:ℝ) ≤ Real.exp (R^2) :=
    (show (c₀:ℝ) ≤ R from hc).trans ((le_self_pow₀ hR₁ (by decide : (2:ℕ) ≠ 0)).trans
      (by linarith [Real.add_one_le_exp (R^2)]))
  have hcard : Fintype.card G = N^d := by
    let j : Fin k × β := (⟨0,by omega⟩, Classical.arbitrary β)
    rw [Fintype.card_congr (Equiv.ofBijective (q j) (hq j)),
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hp : 0 < Fintype.card (Fin k × β → G) * c₀ ^ T * T.factorial :=
    Nat.mul_pos (Nat.mul_pos Fintype.card_pos (pow_pos hc₀ _)) (Nat.factorial_pos _)
  refine ⟨natCast_span_ne_bot hp, ?_⟩
  unfold E
  rw [normalizedLogNorm_natCast]
  rw [Fintype.card_fun, hcard] at hp ⊢
  exact jetCostLog hm₁ hR₁ hlog hd hn hs.2.2.2 hc' ht hT hp

end Q484.CompareFull
