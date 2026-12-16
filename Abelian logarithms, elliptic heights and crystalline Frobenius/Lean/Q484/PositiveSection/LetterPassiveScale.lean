import Q484.PositiveSection.LetterPassiveBudget
import Q484.PositiveSection.LetterPassiveAbsorb
import Q484.Stopping.TargetPassive

namespace Q484.PositiveSection
open Q484.Stopping Q484.Smooth Q484.Scales Filter

theorem letterPassiveScale {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ} (hk : 0 < k)
    (d d₀ : ℕ) (hd : k+75 ≤ d₀) {B : ℝ} (hb : 1 ≤ B) :
    ∀ᶠ i in atTop,
    let R := smoothR (m i)
    let n := Fintype.card (Fin k × Fin ⌈(X (m i))^3⌉₊)
    let J := m i * ⌈R⌉₊^(k+65)
    let N := m i ^ k
    let H := R ^ 2
    let z := (2:ℝ)^((m i:ℝ)*R^(k+70))
    1 ≤ z ∧ 1+(d:ℝ)*(B*(N+(N:ℝ)*J)) ≤ Real.exp H ∧
    (∀ f : ℕ, f ≤ (J^d*N^d)^n →
      (f:ℝ) * (Real.exp ((J:ℝ)*H)^n * simplexLoss d J B ^ n) ≤ z) ∧
    (∀ s u f : ℕ, s ≤ ⌈R⌉₊^(k+3) → u ≤ ⌈R⌉₊^(k+3) → f ≤ ⌈R⌉₊^(k+3) →
      let T := jetOrder (m i) + f*(m i-1)
      (T:ℝ) * (1+(u:ℝ)*(s*(Real.exp H)^n))^T ≤ z) ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ (2:ℝ)^(auxU k (m i) / 2) →
      max z (x*((x*(z*z))*z))+1 ≤ (2:ℝ)^((m i:ℝ)*R^(d₀-1)) := by
  filter_upwards [target_passive scale hk d hb, target_rows_real scale hk,
    scale.m_top.eventually (letterPassiveBudget k), scale.m_top.eventually (letterPassiveAbsorb k d₀ hd),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i h hn hm hu hr
  intro R n J N H z
  have hR : 1 ≤ R := hr
  have hRp : 0 < R := zero_lt_one.trans_le hR
  refine ⟨Real.one_le_rpow (by norm_num) (by positivity),h.1,h.2,?_,hu⟩
  intro s u f hs huf hf T
  have hn' : n ≤ ⌈R⌉₊ := by
    exact_mod_cast (show (n:ℝ) ≤ (⌈R⌉₊:ℝ) from (show (n:ℝ) ≤ R from hn).trans (Nat.le_ceil _))
  have hn'' : n ≤ ⌈R⌉₊^2 := hn'.trans (Nat.le_self_pow (by decide) _)
  exact (hm s u f n hs huf hf hn'').trans (Real.rpow_le_rpow_of_exponent_le
    (by norm_num) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) (Nat.cast_nonneg _)))

end Q484.PositiveSection
