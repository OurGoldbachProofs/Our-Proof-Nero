import Q484.JointCrystal.CurveBoxHSection
import Q484.HeightGrid.HSection

namespace Q484.JointCrystal
open PowerSeries Q484.HeightGrid
noncomputable section
set_option maxHeartbeats 2400000

variable {K V : Type} [NormedField K] [CharZero K] [CompleteSpace K]
    [IsUltrametricDist K] [AddCommGroup V]

def curveBoxHIntegral (U : PowerSeries K) (a : V → PowerSeries K)
    (b : V → K) (m : V → V → K) (q : K) (B r : ℝ)
    (hu : constantCoeff U = 1) (ha : ∀ z, z ≠ 0 → constantCoeff (a z) = -1)
    (hb : ∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ -y → b (x+y) = b x + b y - m x y)
    (hR : ∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ -y →
      (X*U) * derivative (-((X*U) * C (m x y) + a (x+y))) =
        (derivative (X*U) + a x + a y - (X*U) * C (m x y) - a (x+y)) *
          (-((X*U) * C (m x y) + a (x+y))))
    (hB : 0 ≤ B) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hfac : ∀ n : ℕ, r^n ≤ ‖(n.factorial : K)‖)
    (hU : ∀ n, ‖U.coeff n‖ ≤ B^n) (hA : ∀ z, z ≠ 0 → ∀ n, ‖(a z).coeff n‖ ≤ B^n)
    (hbu : ∀ z, z ≠ 0 → ‖b z‖ ≤ B)
    (hq : 2*(B/r/r)*‖q‖ < 1) : CurveBoxHSeries K V where
  s := X*U
  H := fun z => hSection U (a z) (b z)
  a := a
  b := b
  m := m
  q := q
  A := 1
  B := B/r/r
  hs := mul_ne_zero PowerSeries.X_ne_zero (fun he => by simp [he] at hu)
  hs₀ := by simp
  ha := ha
  h₀ := fun _ _ => hSection_zero _ _ _
  hd := fun z hz => hSection_deriv _ hu (ha z hz)
  hb := hb
  hR := hR
  hH := by
    intro z hz n
    rw [one_mul]
    exact (hSection_bound hu hU (hA z hz) (hbu z hz) hB hr hr₁ hfac n).1
  hbound := by
    intro x y hx hy hne hop n
    have hz : x+y ≠ 0 := fun e => hop (eq_neg_of_add_eq_zero_left e)
    have hm : ‖m x y‖ ≤ B := by
      have he : m x y = b x + b y - b (x+y) := by rw [hb x y hx hy hne hop]; abel
      rw [he, sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hbu x hx) (hbu y hy)))
          (by rw [norm_neg]; exact hbu _ hz))
    have ht : B ≤ B/r := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right hB hr₁)
    have ht' : B/r ≤ B/r/r := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right (by positivity) hr₁)
    rw [one_mul, map_neg, norm_neg, map_add]
    refine le_trans ((IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ?_ (hA _ hz n))) (pow_le_pow_left₀ hB (ht.trans ht') n)
    rw [mul_comm _ (C _), coeff_C_mul, norm_mul]
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_succ_X_mul, pow_succ']
      exact mul_le_mul hm (hU n) (norm_nonneg _) hB
  hA := le_rfl
  hB := by positivity
  hq := by simpa only [one_add_one_eq_two] using hq

end
end Q484.JointCrystal


