import Q484.JointCrystal.CurveBoxHSection

namespace Q484.JointCrystal
open PowerSeries Q484.HeightGrid
noncomputable section

variable (K V : Type) [NormedField K] [AddCommGroup V]

private theorem curveBoxOneCoeff (n : ℕ) :
    ‖(1 : PowerSeries K).coeff n‖ ≤ (1 : ℝ) * 1 ^ n := by
  cases n <;> simp [coeff_one]

def curveBoxHTrivial : CurveBoxHSeries K V where
  s := X
  H := fun _ => 1
  a := fun _ => -1
  b := fun _ => 0
  m := fun _ _ => 0
  q := 0
  A := 1
  B := 1
  hs := PowerSeries.X_ne_zero
  hs₀ := by simp
  ha := by intros; simp
  h₀ := by intros; simp
  hd := by intros; simp
  hb := by intros; simp
  hR := by intros; simp
  hH := fun _ _ n => curveBoxOneCoeff K n
  hbound := by
    intro x y _ _ _ _ n
    simpa only [map_zero, mul_zero, zero_add, neg_neg] using curveBoxOneCoeff K n
  hA := le_rfl
  hB := zero_le_one
  hq := by simp

private theorem curveBoxOneValue : hValue (1 : PowerSeries K) 0 = 1 := by
  unfold hValue
  rw [tsum_eq_single 0]
  · simp [coeff_zero_eq_constantCoeff]
  · intro n hn
    simp [zero_pow hn]

@[simp] theorem curveBoxHTrivial_value (x : V) :
    (curveBoxHTrivial K V).value x = 1 :=
  curveBoxOneValue K

@[simp] theorem curveBoxHTrivial_factor (x y : V) :
    (curveBoxHTrivial K V).factor x y = 1 := by
  simp [CurveBoxHSeries.factor, curveBoxHTrivial, curveBoxOneValue]

end
end Q484.JointCrystal
