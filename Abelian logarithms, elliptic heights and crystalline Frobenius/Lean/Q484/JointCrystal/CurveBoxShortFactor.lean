import Q484.JointCrystal.CurveBoxShort
import Q484.JointCrystal.CurveBoxHFactor

namespace Q484.JointCrystal.CurveBoxShort
open PowerSeries Q484.HeightGrid
noncomputable section
set_option maxHeartbeats 2600000

variable {K V : Type} [NormedField K] [CharZero K] [CompleteSpace K]
    [IsUltrametricDist K] [AddCommGroup V] (D : CurveBoxShort K V)

def multiplier (t : K) (u v : V) :=
  (-hValue (hParameter D.X₀ D.Y₀) t *
    (D.m u v + ((hValue (hRInv D.Y₀) t)⁻¹ - D.y (u+v)) /
      (2*((hValue (hQInv D.X₀) t)⁻¹ - D.x (u+v)))))⁻¹

theorem series_factor (t : K) (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hfac : ∀ n : ℕ, r^n ≤ ‖(n.factorial : K)‖)
    (ht : 2*(D.B/r/r)*‖t‖ < 1)
    (hq : hValue (hQInv D.X₀) t ≠ 0) (hR : hValue (hRInv D.Y₀) t ≠ 0)
    (u v : V) (hz : u+v ≠ 0) (hx : (hValue (hQInv D.X₀) t)⁻¹ ≠ D.x (u+v)) :
    (D.series t r hr hr₁ hfac ht).factor u v = D.multiplier t u v := by
  have hB := zero_le_one.trans D.hB
  have he : D.B ≤ D.B/r := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right hB hr₁)
  have hf : D.B/r ≤ D.B/r/r := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right (by positivity) hr₁)
  have ht' : D.B * ‖t‖ < 1 :=
    (mul_le_mul_of_nonneg_right ((he.trans hf).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2))) (norm_nonneg t)).trans_lt ht
  obtain ⟨hs,hqB,hrB⟩ := hParameter_bound D.hx D.hy D.hB D.h₂ D.hX D.hY
  have hs' := (curveBoxHParameter D.g₂ D.g₃ D.X₀ D.Y₀ D.hx D.hy D.curve D.ode).2.2.2.2.2
  change (hValue (-(X * (D.X₀ * D.Y₀⁻¹) * C (D.m u v) + D.a (u+v))) t)⁻¹ = _
  rw [← mul_assoc X D.X₀]
  exact congrArg Inv.inv (curveBoxHFactor (s := hParameter D.X₀ D.Y₀) (m := D.m u v) (A := 1) (B := D.B)
    (D.unitData _ hz).2.2 hs' (by simpa using hqB) (by simpa using hrB)
    (by simpa [hParameter] using hs) (by simpa using (D.unitData _ hz).2.1) hB ht' hq hR hx)

end
end Q484.JointCrystal.CurveBoxShort

