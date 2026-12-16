import Q484.Scales.Paper
import Q484.Smooth.IdealNorm

namespace Q484.ExtensionsFull
open Filter Q484.Scales Q484.Smooth NumberField
set_option maxHeartbeats 2400000

private theorem orbitArchCost (bits U₀ M₀ T waves dim r n : ℕ) (opBound K : ℝ)
    (hK : 2 ≤ K) (hw : (waves : ℝ) ≤ (2:ℝ)^K) (hd : (dim : ℝ) ≤ (2:ℝ)^K)
    (hr : (r : ℝ) ≤ (2:ℝ)^K) (hop₀ : 0 ≤ opBound) (hop : opBound ≤ (2:ℝ)^K)
    (hc : (2:ℝ)^(2*U₀+2*M₀+T+1) ≤ (2:ℝ)^K) (hm : (2:ℝ)^M₀ ≤ (2:ℝ)^K) :
    let arch := (dim:ℝ)^(n+1) * (2^M₀ + 2/(2:ℝ)^bits)^2 *
      ((waves:ℝ) * ((1+2/(2:ℝ)^bits) * opBound) +
      (r:ℝ) * (1+2/(2:ℝ)^bits) * (2^(2*U₀+2*M₀+T+1)+2/(2:ℝ)^bits))^n
    Real.logb 2 (max 1 arch) ≤ K * (5*(n:ℝ)+5) := by
  intro arch
  let X := (2:ℝ)^K
  have hX : 4 ≤ X := by
    calc
      (4:ℝ) = (2:ℝ)^(2:ℝ) := by norm_num
      _ ≤ X := Real.rpow_le_rpow_of_exponent_le (by norm_num) hK
  have hx : 1 ≤ X := by linarith
  have hx₀ : 0 ≤ X := zero_le_one.trans hx
  change (waves:ℝ) ≤ X at hw
  change (dim:ℝ) ≤ X at hd
  change (r:ℝ) ≤ X at hr
  change opBound ≤ X at hop
  change (2:ℝ)^(2*U₀+2*M₀+T+1) ≤ X at hc
  change (2:ℝ)^M₀ ≤ X at hm
  have he : 2 / (2:ℝ)^bits ≤ 2 :=
    div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have hb : 1 + 2/(2:ℝ)^bits ≤ X := by linarith
  have h₁ : (2:ℝ)^(2*U₀+2*M₀+T+1)+2/(2:ℝ)^bits ≤ 2*X := by linarith
  have h₂ : (2:ℝ)^M₀+2/(2:ℝ)^bits ≤ X^2 := by nlinarith
  have hstation : (waves:ℝ) * ((1+2/(2:ℝ)^bits) * opBound) +
      (r:ℝ) * (1+2/(2:ℝ)^bits) * (2^(2*U₀+2*M₀+T+1)+2/(2:ℝ)^bits) ≤ X^4 := by
    calc
      _ ≤ X*(X*X) + X*X*(2*X) := add_le_add
        (mul_le_mul hw (mul_le_mul hb hop hop₀ hx₀) (by positivity) hx₀)
        (mul_le_mul (mul_le_mul hr hb (by positivity) hx₀) h₁ (by positivity) (by positivity))
      _ = X^3 * 3 := by ring
      _ ≤ X^3 * X := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = X^4 := by ring
  apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mpr
  have e : (2:ℝ)^(K * (5*(n:ℝ)+5)) = X^(5*n+5) := by
    unfold X
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    push_cast
    rfl
  rw [e]
  refine max_le (one_le_pow₀ hx) ?_
  calc
    arch ≤ X^(n+1) * (X^2)^2 * (X^4)^n :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hd _)
        (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity) (by positivity))
        (pow_le_pow_left₀ (by positivity) hstation _) (by positivity) (by positivity)
    _ = X^(5*n+5) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega

theorem orbitPrice {m D : ℕ → ℕ} (h : PaperScale m D) {a : ℝ} (ha : 0 < a)
    (k : ℕ) (E₀ : ℝ) (hE₀ : 0 ≤ E₀) :
    ∀ᶠ j in atTop,
    let P := precision a (m j) (D j)
    let radius := smoothR (m j)
    let U := auxU k (m j)
    let K := P * radius^E₀
    let Q := (2:ℝ)^K
    ∀ {F : Type} [Field F] [NumberField F] (R den : Ideal (𝓞 F))
      (bits U₀ M₀ T waves dim r L n : ℕ) (opBound : ℝ),
      normalizedLogNorm R / Real.log 2 ≤ K → normalizedLogNorm den / Real.log 2 ≤ K →
      (waves:ℝ) ≤ Q → (dim:ℝ) ≤ Q → (r:ℝ) ≤ Q → 0 ≤ opBound → opBound ≤ Q →
      (2:ℝ)^(2*U₀+2*M₀+T+1) ≤ Q → (2:ℝ)^M₀ ≤ Q → L ≤ U → n ≤ U →
      let arch := (dim:ℝ)^(n+1) * (2^M₀ + 2/(2:ℝ)^bits)^2 *
        ((waves:ℝ) * ((1+2/(2:ℝ)^bits) * opBound) +
        (r:ℝ) * (1+2/(2:ℝ)^bits) * (2^(2*U₀+2*M₀+T+1)+2/(2:ℝ)^bits))^n
      (2*normalizedLogNorm R + (n:ℝ) * (2*normalizedLogNorm R +
        normalizedLogNorm (den^L))) / Real.log 2 + Real.logb 2 (max 1 arch) ≤
        P * radius^(E₀+3) := by
  filter_upwards [h.m_top.eventually (eventually_ge_atTop 2),
    h.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 16),
    (h.U_R k 1 zero_lt_one).def zero_lt_one] with j hm hd hr hu
  intro P radius U K Q F _ _ R den bits U₀ M₀ T waves dim r L n opBound
    hR hden hw hdim hrank hop₀ hop hc hM hL hn arch
  have hr16 : 16 ≤ radius := hr
  have hr1 : 1 ≤ radius := by linarith
  have hr0 : 0 < radius := by linarith
  have hp : 2 ≤ P := by
    unfold P precision
    exact (show (2:ℝ) ≤ (m j:ℝ) by exact_mod_cast hm).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _)
        (Real.one_le_rpow (by exact_mod_cast hd) (by positivity)))
  have hK : 2 ≤ K := hp.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hr1 hE₀))
  have hk : 0 ≤ K := by linarith
  have hu' : (U:ℝ) ≤ radius := by
    simp only [Real.rpow_one, Real.norm_eq_abs, Nat.abs_cast, abs_of_pos (smoothR_pos _),
      one_mul] at hu
    exact hu
  have hn' := (Nat.cast_le.mpr hn : (n:ℝ) ≤ U).trans hu'
  have hL' := (Nat.cast_le.mpr hL : (L:ℝ) ≤ U).trans hu'
  have ha' := orbitArchCost bits U₀ M₀ T waves dim r n opBound K hK hw hdim hrank hop₀ hop hc hM
  have hpow : normalizedLogNorm (den^L) = (L:ℝ)*normalizedLogNorm den := by
    unfold normalizedLogNorm
    rw [map_pow, Nat.cast_pow, Real.log_pow, mul_div_assoc]
  rw [hpow, Real.rpow_add hr0, ← mul_assoc P,
    show radius^(3:ℝ) = radius^3 by norm_cast]
  calc
    _ = 2*(normalizedLogNorm R / Real.log 2) +
        (n:ℝ)*(2*(normalizedLogNorm R / Real.log 2) + (L:ℝ)*(normalizedLogNorm den / Real.log 2)) +
        Real.logb 2 (max 1 arch) := by ring
    _ ≤ 2*K + radius*(2*K + radius*K) + K*(5*radius+5) := by
      refine add_le_add (add_le_add (by linarith only [hR])
        (mul_le_mul_of_nonneg_left (add_le_add (by linarith only [hR])
          ((mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg L)).trans
            (mul_le_mul_of_nonneg_right hL' hk))) (Nat.cast_nonneg n) |>.trans
          (mul_le_mul_of_nonneg_right hn' (by positivity)))) ?_
      exact ha'.trans (mul_le_mul_of_nonneg_left (by linarith only [hn']) hk)
    _ = K*(7 + 7*radius + radius^2) := by ring
    _ ≤ K * radius^3 := by
      apply mul_le_mul_of_nonneg_left _ hk
      nlinarith only [hr16, mul_le_mul_of_nonneg_right hr16 (sq_nonneg radius),
        mul_le_mul_of_nonneg_right hr16 hr0.le]

#print axioms orbitPrice

theorem orbitOpBound {m D : ℕ → ℕ} (h : PaperScale m D) {a : ℝ} (ha : 0 < a)
    (k : ℕ) (E₀ : ℝ) (hE₀ : 0 ≤ E₀) :
    ∀ᶠ j in atTop,
    let P := precision a (m j) (D j)
    let radius := smoothR (m j)
    let K := P * radius^E₀
    let Q := (2:ℝ)^K
    ∀ (dim L d : ℕ) (mass gridBound : ℝ), L ≤ auxU k (m j) →
      (dim:ℝ) ≤ Q → 0 ≤ mass → mass ≤ Q →
      (d:ℝ) * Real.logb 2 (max 1 gridBound) ≤ K →
      (1+(dim:ℝ)*mass)^L * (max 1 gridBound)^(L*d) ≤ (2:ℝ)^(P*radius^(E₀+1)) := by
  filter_upwards [h.m_top.eventually (eventually_ge_atTop 1),
    h.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    (h.U_R k 1 zero_lt_one).def (by norm_num : (0:ℝ) < 1/4)] with j hm hd hr hu
  intro P radius K Q dim L d mass gridBound hL hdim hm₀ hmass hg
  have hr1 : 1 ≤ radius := hr
  have hr0 : 0 < radius := zero_lt_one.trans_le hr1
  have hp : 1 ≤ P := by
    unfold P precision
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
      (Real.one_le_rpow (by exact_mod_cast hd) (by positivity))
  have hk : 1 ≤ K := one_le_mul_of_one_le_of_one_le hp (Real.one_le_rpow hr1 hE₀)
  have hQ : 2 ≤ Q := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) hk
  have hq : 0 ≤ Q := by linarith
  have h₁ : 1+(dim:ℝ)*mass ≤ Q^3 := by
    have he := mul_le_mul hdim hmass hm₀ hq
    nlinarith only [he,hQ,mul_le_mul_of_nonneg_right hQ (sq_nonneg Q)]
  have h₂ : (max 1 gridBound)^d ≤ Q := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity)).mp
    rw [Real.logb_pow]
    exact hg
  have h₃ : 4*(L:ℝ) ≤ radius := by
    simp only [Real.rpow_one, Real.norm_eq_abs, Nat.abs_cast, abs_of_pos (smoothR_pos _)] at hu
    have hL' : (L:ℝ) ≤ (1/4:ℝ)*radius := (Nat.cast_le.mpr hL).trans hu
    linarith
  rw [Nat.mul_comm L d, pow_mul, ← mul_pow]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul h₁ h₂ (by positivity) (by positivity)) L).trans ?_
  rw [← pow_succ, ← pow_mul, Real.rpow_add hr0, Real.rpow_one, ← mul_assoc P]
  change ((2:ℝ)^K)^(4*L) ≤ (2:ℝ)^(K*radius)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_left (by simpa using h₃) (zero_le_one.trans hk)

#print axioms orbitOpBound
end Q484.ExtensionsFull
