import Q484.HeightGrid.HSection
import Q484.HeightGrid.HValueUnit
import Q484.JointCrystal.CurveBoxHProduct

namespace Q484.HeightGrid
open PowerSeries
noncomputable section
variable {K : Type*} [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]

theorem hSection_cocycle {U a b l : PowerSeries K} {x y z m q : K} {B r : ℝ}
    (hu : constantCoeff U = 1) (ha : constantCoeff a = -1)
    (hb : constantCoeff b = -1) (hl : constantCoeff l = -1)
    (hxy : z = x+y-m)
    (hR : (X*U) * derivative (-((X*U)*C m + l)) =
      (derivative (X*U) + a + b - (X*U)*C m - l) * (-((X*U)*C m + l)))
    (hU : ∀ n, ‖U.coeff n‖ ≤ B^n) (hA : ∀ n, ‖a.coeff n‖ ≤ B^n)
    (hB' : ∀ n, ‖b.coeff n‖ ≤ B^n) (hL : ∀ n, ‖l.coeff n‖ ≤ B^n)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (hz : ‖z‖ ≤ B) (hm : ‖m‖ ≤ B)
    (hB : 0 ≤ B) (hr : 0 < r) (hr1 : r ≤ 1)
    (hfac : ∀ n : ℕ, r^n ≤ ‖(n.factorial : K)‖)
    (hq : B/r/r * ‖q‖ < 1) :
    hValue (hSection U a x) q ≠ 0 ∧ hValue (hSection U b y) q ≠ 0 ∧
    hValue (hSection U l z) q ≠ 0 ∧
    hValue (hSection U a x) q * hValue (hSection U b y) q =
      hValue (-((X*U)*C m + l)) q * hValue (hSection U l z) q := by
  have hu' : U ≠ 0 := fun h => by simp [h] at hu
  have hs : (X * U : PowerSeries K) ≠ 0 := mul_ne_zero PowerSeries.X_ne_zero hu'
  have he := Q484.JointCrystal.curveBoxHProduct hs (by simp) hl
    (hSection_zero U a x) (hSection_zero U b y) (hSection_zero U l z) hxy
    (hSection_deriv x hu ha) (hSection_deriv y hu hb) (hSection_deriv z hu hl) hR
  have h₁ := hSection_bound hu hU hA hx hB hr hr1 hfac
  have h₂ := hSection_bound hu hU hB' hy hB hr hr1 hfac
  have h₃ := hSection_bound hu hU hL hz hB hr hr1 hfac
  have hrB : 0 ≤ B/r/r := by positivity
  refine ⟨(hValue_unit (hSection_zero U a x) h₁ hrB hq).1,
    (hValue_unit (hSection_zero U b y) h₂ hrB hq).1,
    (hValue_unit (hSection_zero U l z) h₃ hrB hq).1,
    hValue_cocycle (A := 1) he (fun n => by simpa using (h₁ n).1)
      (fun n => by simpa using (h₂ n).1) ?_
      (fun n => by simpa using (h₃ n).1) hrB hq⟩
  intro n
  have hb' : B ≤ B/r/r := (le_div_self hB hr hr1).trans
    (le_div_self (by positivity) hr hr1)
  rw [one_mul, map_neg, norm_neg, map_add]
  apply le_trans _ (pow_le_pow_left₀ hB hb' n)
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  refine max_le ?_ (hL n)
  rw [coeff_mul_C, norm_mul]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [coeff_succ_X_mul, pow_succ]
    exact mul_le_mul (hU n) hm (norm_nonneg _) (by positivity)

end
end Q484.HeightGrid
