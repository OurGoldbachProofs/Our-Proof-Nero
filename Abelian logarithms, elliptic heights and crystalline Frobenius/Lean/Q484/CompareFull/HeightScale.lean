import Q484.Scales.TensorScale
import Q484.Scales.TensorBudget
import Q484.Scales.Absorption
import Q484.Smooth.IdealNorm

namespace Q484.CompareFull
open Q484.Scales Q484.Smooth Filter
open scoped NumberField
set_option maxHeartbeats 2000000

private theorem heightBits {U : ℕ} {W budget A : ℝ}
    (hu : 1024 ≤ (U:ℝ)) (ha : (U:ℝ)^400 ≤ A)
    (hw : W ≤ A) (hb : budget ≤ A) :
    (gridBits U ⌊W⌋₊ ⌈budget⌉₊ : ℝ) ≤ 32*A*(U:ℝ)^3 := by
  have hu1 : 1 ≤ (U:ℝ) := by linarith
  have huA : (U:ℝ) ≤ A := by
    simpa only [pow_one] using (pow_le_pow_right₀ hu1 (by decide : 1 ≤ 400)).trans ha
  have hf : (⌊W⌋₊:ℝ) ≤ A := by
    rcases le_total 0 W with h|h
    · exact (Nat.floor_le h).trans hw
    · rw [Nat.floor_of_nonpos h, Nat.cast_zero]
      linarith
  have hc : (⌈budget⌉₊:ℝ) ≤ A+1 :=
    (Nat.cast_le.mpr (Nat.ceil_mono hb)).trans (Nat.ceil_lt_add_one (by linarith : 0 ≤ A)).le
  have hM : (gridM U ⌊W⌋₊ : ℝ) ≤ 2*A := by
    unfold gridM
    push_cast
    linarith
  have hT : (gridT U ⌈budget⌉₊ : ℝ) ≤ 4*A := by
    unfold gridT
    push_cast
    linarith
  have hp : (gridP U ⌊W⌋₊ : ℝ) ≤ 7*A*(U:ℝ)^3 := by
    unfold gridP
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hA := le_mul_of_one_le_right (by linarith : 0 ≤ A) (one_le_pow₀ hu1 (n := 3))
  unfold gridBits
  push_cast
  linarith

theorem heightScale {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 2 ≤ k) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ i in atTop,
    let m := seq i
    let U := auxU k m
    let R := smoothR m
    ∀ {K : Type} [Field K] [NumberField K] {n : ℕ} {W budget : ℝ}
      {J G : Ideal (𝓞 K)},
      let bits := gridBits U ⌊W⌋₊ ⌈budget⌉₊
      n+1 ≤ U → W ≤ (m:ℝ)*R^C → budget ≤ (m:ℝ)*R^C →
      normalizedLogNorm J ≤ budget * Real.log 2 →
      normalizedLogNorm G = 2*(bits*Real.log 2)+(n:ℝ)*(2*(bits*Real.log 2)+normalizedLogNorm J) →
      normalizedLogNorm G / Real.log 2 + ((bits*(8*U):ℕ):ℝ) ≤ (m:ℝ)*R^(C+1) := by
  filter_upwards [scale.grid_scales (by omega : 0 < k), scale.precision_square 0 1,
    scale.m_top.eventually (eventually_ge_atTop 1)] with i hg hs hm
  intro m U R K _ _ n W budget J G bits hn hw hb hj he
  obtain ⟨hu,_,hr,_,_,_,hup⟩ := hg
  rw [gridY_cube] at hr hup
  have hR : 1 ≤ R := hr
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hRm : R ≤ (m:ℝ) := by
    apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < m)
    simpa only [precision, mul_zero, Real.rpow_zero, mul_one, Real.rpow_one, pow_two] using hs
  have hu' : 1024 ≤ (U:ℝ) := by exact_mod_cast hu
  have hu1 : 1 ≤ (U:ℝ) := by linarith
  let A := (m:ℝ)*R^C
  have hA : 0 ≤ A := by unfold A; positivity
  have huA : (U:ℝ)^400 ≤ A :=
    (pow_le_pow_right₀ hu1 (by decide : 400 ≤ 1203)).trans
      (hup.trans (hRm.trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
        (Real.one_le_rpow hR hC))))
  have hbits : (bits:ℝ) ≤ 32*A*(U:ℝ)^3 := heightBits hu' huA hw hb
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hj' : normalizedLogNorm J / Real.log 2 ≤ A := ((div_le_iff₀ hlog).mpr hj).trans hb
  have hn' : (n:ℝ) ≤ U := by exact_mod_cast (show n ≤ U by omega)
  have hcost : normalizedLogNorm G / Real.log 2 ≤
      2*(bits:ℝ) + (U:ℝ)*(2*(bits:ℝ)+A) := by
    rw [he, add_div, mul_div_assoc, mul_div_cancel_right₀ _ hlog.ne',
      mul_div_assoc, add_div, mul_div_assoc, mul_div_cancel_right₀ _ hlog.ne']
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hj')
      (Nat.cast_nonneg n)).trans (mul_le_mul_of_nonneg_right hn' (by positivity)))
  have hcost' : (bits:ℝ)*(U:ℝ) ≤ 32*A*(U:ℝ)^4 := by
    rw [show (U:ℝ)^4 = (U:ℝ)^3*U by ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbits (Nat.cast_nonneg _)
  have huR : 1024*(U:ℝ)^4 ≤ R := by
    refine (mul_le_mul_of_nonneg_right hu' (by positivity : 0 ≤ (U:ℝ)^4)).trans ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ hu1 (by decide : 5 ≤ 1203)).trans hup
  have h₁ := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) bits) hu1
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by decide : 1 ≤ 4)) hA
  rw [pow_one] at h₂
  rw [Real.rpow_add hR0, Real.rpow_one, ← mul_assoc (m:ℝ) (R^C) R]
  change normalizedLogNorm G / Real.log 2 + ((bits*(8*U):ℕ):ℝ) ≤ A*R
  push_cast
  linarith only [hcost, hcost', h₁, h₂, mul_le_mul_of_nonneg_left huR hA,
    mul_nonneg hA (by positivity : 0 ≤ (U:ℝ)^4)]

end Q484.CompareFull
