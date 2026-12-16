import Q484.Upper.RawLetterBounds
import Q484.Upper.TargetHeight
import Q484.Upper.NodeSelectionScale
import Q484.Compression.CosetPowerScale

namespace Q484.Upper
open Q484.Smooth Q484.Compression Q484.Corners Q484.Scales Filter
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

private theorem nodeTowerSmall {n : ℕ} {t : ℝ} (hn : (n:ℝ) ≤ t) :
    (n:ℝ) ≤ (2:ℝ)^t := by
  have h : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  rw [← Real.rpow_natCast] at h
  exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hn)

private theorem nodeTowerBeta {m D : ℕ → ℕ} (scale : PaperScale m D) :
    ∀ᶠ i in atTop, (⌈X (m i)^3⌉₊:ℝ) ≤ smoothR (m i) := by
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 2),
    (scale.U_R 1 1 (by norm_num : (0:ℝ) < 1)).def (by norm_num : (0:ℝ) < 1)] with i hm hu
  have hx : 1 ≤ X (m i) := by
    rw [X, Real.logb, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), one_mul]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hm)
  have hh : ⌈X (m i)^3⌉₊ ≤ auxU 1 (m i) :=
    Nat.ceil_mono (pow_le_pow_right₀ hx (by norm_num : 3 ≤ 10*1))
  simp only [Real.rpow_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (auxU 1 (m i))),
    abs_of_pos (smoothR_pos _)] at hu
  exact (Nat.cast_le.mpr hh).trans hu

theorem nodeTowerHeight {m D : ℕ → ℕ} (scale : PaperScale m D) (k₁ d k : ℕ)
    (e : ℕ) (direction : (Fin k₁ → Fin d) → ℂ)
    (c : ℝ) (hc : ((2*(k₁+65):ℕ):ℝ) ≤ c) :
    ∀ᶠ i in atTop,
    let R := smoothR (m i)
    let β := Fin ⌈X (m i)^3⌉₊
    let J₀ := m i * ⌈R⌉₊^(k₁+65)
    let N := m i ^ k
    let b₁ := (m i:ℝ)^e
    ∀ (J n : ℕ) (δ : ℝ) (M₀ : Fin k₁ → Matrix (Fin d) (Fin d) ℂ),
      (J:ℝ) ≤ m i * R^c → (n:ℝ) ≤ 2^((m i:ℝ)*R^c) → δ ≤ 1 →
      (∀ t j l, ‖M₀ t j l‖ ≤ b₁) →
      1 + d * (b₁ * (N + (N:ℝ)*J₀)) ≤ Real.exp (R^c) ∧
      ((N:ℝ)*J₀)^Fintype.card (Fin k₁) ≤ (2:ℝ)^(R^(10*c)) ∧
      (∀ g, ‖globalFullTransform M₀ direction g‖ + δ ≤ (2:ℝ)^(R^c)) ∧
      (n:ℝ) * (Real.exp (J₀ * R^c) ^ Fintype.card (Fin k₁ × β) *
        globalProperEntryBound (Fin k₁) β d (m i) J b₁) ≤ (2:ℝ)^((m i:ℝ)*R^(10*c)) ∧
      (n:ℝ) * (globalProperEntryBound (Fin k₁) β d (m i) J b₁ *
        simplexLoss d J₀ b₁ ^ Fintype.card (Fin k₁ × β)) ≤ (2:ℝ)^((m i:ℝ)*R^(10*c)) ∧
      0 ≤ cornerEntryBound (Fin k₁) β (Fin d) (m i) J ((N:ℝ)*J₀) (2^(R^c)) ∧
      cornerEntryBound (Fin k₁) β (Fin d) (m i) J ((N:ℝ)*J₀) (2^(R^c)) ≤
        (2:ℝ)^((m i:ℝ)*R^(10*c)) := by
  push_cast at hc
  have hc2 : 2 ≤ c := by linarith [Nat.cast_nonneg (α := ℝ) k₁]
  have top := smooth_top.comp scale.m_top
  filter_upwards [nodeTowerBeta scale, scale.precision_square 0 c,
    nodeSelectionScale scale (Fin d) k₁ (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 1),
    scale.m_top.eventually (targetHeight (Fin k₁) d (e+k) 1 le_rfl direction c hc2),
    coset_power_scale scale (k+2) 0 0 c (by linarith),
    scale.m_top.eventually (eventually_ge_atTop 1),
    coset_power_scale scale e 0 0 c (by linarith),
    coset_power_scale scale (e*k₁+1) 0 0 c (by linarith),
    (tendsto_natCast_atTop_atTop.comp scale.m_top).eventually
      (eventually_ge_atTop ((∑ x, ‖direction x‖)+1)),
    top.eventually (eventually_ge_atTop 12), top.eventually (eventually_ge_atTop (k₁:ℝ)),
    top.eventually (eventually_ge_atTop (d:ℝ))] with i hb hp hs htarget hpow hm hbp htp htotal hr hα hd
  intro R β J₀ N b₁ J n δ M₀ hJ hn hδ hM
  have hR : 12 ≤ R := hr
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hRt : R ≤ R^c := by
    simpa using Real.rpow_le_rpow_of_exponent_le hR1 (by linarith : (1:ℝ) ≤ c)
  have hceil : (⌈R⌉₊:ℝ) ≤ R^2 := by nlinarith [Nat.ceil_lt_add_one hR0]
  have hJ₀ : (J₀:ℝ) ≤ m i*R^c := by
    unfold J₀
    rw [Nat.cast_mul, Nat.cast_pow]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hceil (k₁+65)).trans ?_
    rw [← pow_mul, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hR1
    push_cast
    exact hc
  simp only [precision, mul_zero, Real.rpow_zero, mul_one] at hp
  have hj : J₀ ≤ m i ^ 2 := by exact_mod_cast hJ₀.trans hp
  have hmb : (1:ℝ) ≤ m i := by exact_mod_cast hm
  have hb₁ : 1 ≤ b₁ := one_le_pow₀ hmb
  have hbm : b₁ ≤ (2:ℝ)^(R^c) := by
    have hh := (hbp (fun _ => 0) (fun _ => by simp)).2
    rw [Nat.cast_pow] at hh
    exact hh
  obtain ⟨hr₀,hP₀,_⟩ := htarget J₀ hj δ hδ (fun _ => 0) (by intros; simp)
  have heq : ((m i ^ (e+k):ℕ):ℝ) = b₁ * N := by
    unfold b₁ N
    rw [pow_add, Nat.cast_mul, Nat.cast_pow]
  rw [heq, one_mul] at hr₀
  rw [heq] at hP₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_add b₁, ← mul_assoc b₁]
    exact hr₀
  · have hn' : (N:ℝ) ≤ b₁ * N := le_mul_of_one_le_left (Nat.cast_nonneg _) hb₁
    refine (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg J₀)) _).trans (hP₀.trans ?_)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith))
  · intro g
    have htp' := (htp (fun _ => 0) (fun _ => by simp)).2
    rw [Nat.cast_pow, pow_succ, pow_mul] at htp'
    have hnorm : ‖globalFullTransform M₀ direction g‖ ≤ b₁^k₁ * ∑ x, ‖direction x‖ := by
      unfold globalFullTransform
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [norm_mul, norm_prod]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa using (Finset.prod_le_prod₀ (s := Finset.univ)
        (fun t _ => norm_nonneg (M₀ t (x t) (g t))) (fun t _ => hM t (x t) (g t)))
    have h1 : 1 ≤ b₁^k₁ := one_le_pow₀ hb₁
    refine le_trans ?_ htp'
    change ‖globalFullTransform M₀ direction g‖ + δ ≤ b₁^k₁ * (m i:ℝ)
    exact (add_le_add hnorm (hδ.trans h1)).trans
      (by simpa only [Function.comp_apply, mul_add, mul_one] using
        mul_le_mul_of_nonneg_left htotal (zero_le_one.trans h1))
  have hpow' := (hpow (fun _ => 0) (fun _ => by simp)).2
  rw [Nat.cast_pow] at hpow'
  have hm' : (1:ℝ) ≤ m i := by exact_mod_cast hm
  have hm2 : (m i:ℝ) ≤ (2:ℝ)^(R^c) :=
    (le_self_pow₀ hm' (by omega : k+2 ≠ 0)).trans hpow'
  have hu : (N:ℝ)*J₀ ≤ (2:ℝ)^(R^c) := by
    unfold N
    rw [Nat.cast_pow]
    rw [pow_add] at hpow'
    exact (mul_le_mul_of_nonneg_left (hJ₀.trans hp) (by positivity : 0 ≤ (m i:ℝ)^k)).trans hpow'
  have hβ : (Fintype.card β:ℝ) ≤ R := by rw [Fintype.card_fin]; exact hb
  have ha : (Fintype.card (Fin k₁):ℝ) ≤ R := by rw [Fintype.card_fin]; exact hα
  have hab : (Fintype.card (Fin k₁ × β):ℝ) ≤ R^c := by
    rw [Fintype.card_prod, Nat.cast_mul]
    refine (mul_le_mul ha hβ (Nat.cast_nonneg _) hR0).trans ?_
    rw [← sq, ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hR1 hc2
  have hf : (Fintype.card (Fin k₁ → β):ℝ) ≤ R^((k₁:ℝ)+1) := by
    rw [Fintype.card_fun, Fintype.card_fin k₁, Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hβ k₁).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hs' : (Fintype.card ↥(allSelections (Fin k₁) (β × Fin d)):ℝ) ≤ R := by
    simpa only [Real.rpow_one] using hs.1
  have hsub (s : Finset ↥(allSelections (Fin k₁) (β × Fin d))) :
      (Fintype.card ↥s:ℝ) ≤ R :=
    (Nat.cast_le.mpr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)).trans hs'
  refine rawLetterBounds (Fin k₁) β hR0 (hR.trans hRt) (ha.trans hRt) (hβ.trans hRt)
    (le_trans hd hRt) (hf.trans (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)))
    hab hJ₀ hJ hb₁ hbm le_rfl hm2 hn hu le_rfl
    (nodeTowerSmall ((hsub _).trans hRt)) (nodeTowerSmall ?_)
  rw [Fintype.card_sum, Nat.cast_add]
  refine (add_le_add (hsub _) hf).trans ?_
  have hle : R ≤ R^((k₁:ℝ)+1) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hR1
      (show (1:ℝ) ≤ (k₁:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) k₁])
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hR1
    (show (k₁:ℝ)+1+1 ≤ c by linarith [Nat.cast_nonneg (α := ℝ) k₁]))
  conv_rhs => rw [Real.rpow_add (by linarith : 0 < R), Real.rpow_one]
  nlinarith

end Q484.Upper


