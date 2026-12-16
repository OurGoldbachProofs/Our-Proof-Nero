import Q484.Scales.PaperDefs
import Q484.Smooth.WaveTransfer

namespace Q484.Scales
open Q484.Smooth

def gridM (U E : ℕ) := E + U^400
def gridP (U E : ℕ) := (2*U+2*gridM U E+1)*U^3
def gridT (U A : ℕ) := U+A+1
def gridBits (U E A : ℕ) :=
  gridP U E + U + (2*U+2*gridM U E + gridT U A + 1) + 4

theorem grid_wave_card {y : ℝ} (hy : 1 ≤ y^3) :
    ((waveIndices y).card : ℝ) ≤ 2*y^3 := by
  simp only [waveIndices, Finset.card_range, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  linarith [Nat.floor_le (show 0 ≤ y^3/2 by linarith)]

theorem grid_rounding {U A P bits : ℕ} {C δ B : ℝ}
    (hc : 0 ≤ C) (hc' : C ≤ 2^U) (hb : B ≤ 2^A)
    (he : δ ≤ 1 / (2:ℝ)^(P+U+2)) (hbits : P+U+A+3 ≤ bits) :
    C * (δ + (2 / (2 : ℝ)^bits) * B) ≤ 1 / 2^(P+1) ∧
    C * (δ + B) ≤ 2^(gridT U A) := by
  have hd : (2:ℝ)^(P+U+A+3) ≤ 2^bits := pow_le_pow_right₀ (by norm_num) hbits
  have hr : 2 / (2:ℝ)^bits * B ≤ 1 / (2:ℝ)^(P+U+2) := by
    calc
      _ ≤ 2 / (2:ℝ)^bits * 2^A := mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ 2 / (2:ℝ)^(P+U+A+3) * 2^A :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num)
          (by positivity) hd) (by positivity)
      _ = _ := by simp only [pow_add]; field_simp <;> ring
  constructor
  · calc
      _ ≤ C * (1 / (2:ℝ)^(P+U+2) + 1 / (2:ℝ)^(P+U+2)) :=
        mul_le_mul_of_nonneg_left (add_le_add he hr) hc
      _ ≤ (2:ℝ)^U * (1 / (2:ℝ)^(P+U+2) + 1 / (2:ℝ)^(P+U+2)) :=
        mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = _ := by simp only [pow_add]; field_simp <;> ring
  · have hd' : δ ≤ 2^A := he.trans ((div_le_self (by norm_num)
        (one_le_pow₀ (by norm_num))).trans (one_le_pow₀ (by norm_num)))
    calc
      _ ≤ C * (2^A + 2^A) := mul_le_mul_of_nonneg_left (add_le_add hd' hb) hc
      _ ≤ (2:ℝ)^U * (2^A + 2^A) := mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = _ := by unfold gridT; rw [pow_add, pow_add]; ring

theorem grid_budget {U E A : ℕ} {y δ B endpoint : ℝ}
    (hy : 1 ≤ y^3) (hR : 2*y^3 ≤ 2^U)
    (hend : endpoint ≤ 2^E) (hb : B ≤ 2^A)
    (he : δ ≤ 1 / (2:ℝ)^(gridP U E+U+2)) :
    endpoint ≤ 2^gridM U E ∧
    ((waveIndices y).card : ℝ) * (δ + (2 / (2 : ℝ)^gridBits U E A) * B) ≤
      1 / 2^(gridP U E+1) ∧
    ((waveIndices y).card : ℝ) * (δ + B) ≤ 2^gridT U A ∧
    gridP U E+U+(2*U+2*gridM U E+gridT U A+1)+4 ≤ gridBits U E A ∧
    U^400 ≤ 2*U+2*gridM U E+1 ∧ (2*U+2*gridM U E+1)*U^3 ≤ gridP U E := by
  have h := grid_rounding (bits := gridBits U E A) (by positivity)
    ((grid_wave_card hy).trans hR) hb he (by unfold gridBits gridT; omega)
  exact ⟨hend.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)),
    h.1, h.2, le_rfl, by unfold gridM; omega, le_rfl⟩

end Q484.Scales
