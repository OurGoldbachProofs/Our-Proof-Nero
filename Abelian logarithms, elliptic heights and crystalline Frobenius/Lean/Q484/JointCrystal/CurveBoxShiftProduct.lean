import Q484.JointCrystal.CurveBoxShort
import Q484.HeightGrid.HValueUnit

namespace Q484.JointCrystal.CurveBoxShort
open PowerSeries Q484.HeightGrid
noncomputable section
set_option maxHeartbeats 3000000

variable {K V : Type} [NormedField K] [CharZero K] [CompleteSpace K]
    [IsUltrametricDist K] [AddCommGroup V] (D : CurveBoxShort K V)

def shiftA (x y : K) := hUnit (C y * hRInv D.Y₀) (C x * hQInv D.X₀)

def shiftH (x y b : K) := hSection (D.X₀ * D.Y₀⁻¹) (D.shiftA x y) b

variable {x₁ y₁ x₂ y₂ x₃ y₃ b₁ b₂ b₃ m : K}
    (he₁ : y₁^2 = 4*x₁^3 - D.g₂*x₁ - D.g₃)
    (he₂ : y₂^2 = 4*x₂^3 - D.g₂*x₂ - D.g₃)
    (hne : x₁ ≠ x₂) (hm : y₂-y₁ = 2*m*(x₂-x₁))
    (hx : x₃ = m^2-x₁-x₂) (hy : y₃ = -y₁-2*m*(x₃-x₁))
    (hb : b₃ = b₁+b₂-m)

include he₁ he₂ hne hm hx hy hb in
omit [CompleteSpace K] [IsUltrametricDist K] in
theorem shiftProduct :
    D.shiftH x₁ y₁ b₁ * D.shiftH x₂ y₂ b₂ =
      -(hParameter D.X₀ D.Y₀ * C m + D.shiftA x₃ y₃) * D.shiftH x₃ y₃ b₃ := by
  have hu : constantCoeff (D.X₀ * D.Y₀⁻¹) = 1 := by simp [D.hx,D.hy]
  have ha (x y : K) : constantCoeff (D.shiftA x y) = -1 := by
    simp [shiftA,hUnit]
  have hs : X * (D.X₀ * D.Y₀⁻¹) ≠ 0 :=
    mul_ne_zero PowerSeries.X_ne_zero (fun h => by rw [h,map_zero] at hu; exact zero_ne_one hu)
  rw [hParameter,mul_assoc X D.X₀]
  refine curveBoxHProduct hs (by simp) (ha x₃ y₃) (hSection_zero _ _ _) (hSection_zero _ _ _)
    (hSection_zero _ _ _) hb (hSection_deriv _ hu (ha x₁ y₁)) (hSection_deriv _ hu (ha x₂ y₂))
    (hSection_deriv _ hu (ha x₃ y₃)) ?_
  obtain ⟨hq,hr,he,hdq,hdr,hs'⟩ := curveBoxHParameter D.g₂ D.g₃ D.X₀ D.Y₀ D.hx D.hy D.curve D.ode
  rw [← mul_assoc X D.X₀]
  exact curveBoxChordSeries _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₁ he₂ hne hm hx hy
    hq hr hQInv_zero he hdq hdr hs' (curveBoxHUnit_identity x₁ y₁ _ _)
    (curveBoxHUnit_identity x₂ y₂ _ _) (curveBoxHUnit_identity x₃ y₃ _ _)

variable {r : ℝ} {t : K} (hr : 0 < r) (hr₁ : r ≤ 1)
    (hfac : ∀ n : ℕ, r^n ≤ ‖(n.factorial : K)‖) (ht : (D.B/r/r)*‖t‖ < 1)

include hr hr₁ hfac ht in
theorem shiftValueData {x y b : K} (h : ‖x‖ ≤ D.B ∧ ‖y‖ ≤ D.B ∧ ‖b‖ ≤ D.B) :
    hValue (D.shiftH x y b) t ≠ 0 ∧
    ∀ n, ‖coeff n (D.shiftH x y b)‖ ≤ 1 * (D.B/r/r)^n := by
  obtain ⟨hu,_,hU,ha,_⟩ := curveBoxHUnit x y D.hx D.hy D.hB D.h₂ D.hX D.hY h.1 h.2.1
  have hB := zero_le_one.trans D.hB
  have hd := hSection_bound hu hU ha h.2.2 hB hr hr₁ hfac
  exact ⟨(hValue_unit (hSection_zero _ _ _) hd (by positivity) ht).1,
    fun n => by rw [one_mul]; exact (hd n).1⟩

include he₁ he₂ hne hm hx hy hb hr hr₁ hfac ht in
theorem shiftValueProduct
    (h₁ : ‖x₁‖ ≤ D.B ∧ ‖y₁‖ ≤ D.B ∧ ‖b₁‖ ≤ D.B)
    (h₂ : ‖x₂‖ ≤ D.B ∧ ‖y₂‖ ≤ D.B ∧ ‖b₂‖ ≤ D.B)
    (h₃ : ‖x₃‖ ≤ D.B ∧ ‖y₃‖ ≤ D.B ∧ ‖b₃‖ ≤ D.B) :
    hValue (D.shiftH x₁ y₁ b₁) t ≠ 0 ∧ hValue (D.shiftH x₂ y₂ b₂) t ≠ 0 ∧
    hValue (D.shiftH x₃ y₃ b₃) t ≠ 0 ∧
    hValue (D.shiftH x₁ y₁ b₁) t * hValue (D.shiftH x₂ y₂ b₂) t =
      hValue (-(hParameter D.X₀ D.Y₀ * C m + D.shiftA x₃ y₃)) t *
        hValue (D.shiftH x₃ y₃ b₃) t := by
  obtain ⟨n₁,H₁⟩ := D.shiftValueData hr hr₁ hfac ht h₁
  obtain ⟨n₂,H₂⟩ := D.shiftValueData hr hr₁ hfac ht h₂
  obtain ⟨n₃,H₃⟩ := D.shiftValueData hr hr₁ hfac ht h₃
  have hB := zero_le_one.trans D.hB
  refine ⟨n₁,n₂,n₃,hValue_cocycle (D.shiftProduct he₁ he₂ hne hm hx hy hb)
    H₁ H₂ ?_ H₃ (by positivity) ht⟩
  intro n
  obtain ⟨_,_,hU,hA,_⟩ := curveBoxHUnit x₃ y₃ D.hx D.hy D.hB D.h₂ D.hX D.hY h₃.1 h₃.2.1
  have hM : ‖m‖ ≤ D.B := by
    have he : m = b₁+b₂-b₃ := by rw [hb]; abel
    rw [he,sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h₁.2.2 h₂.2.2))
        (by rw [norm_neg]; exact h₃.2.2))
  have le : D.B ≤ D.B/r := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right hB hr₁)
  have le' : D.B/r ≤ D.B/r/r := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right (by positivity) hr₁)
  rw [one_mul,map_neg,norm_neg,map_add]
  refine le_trans ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ?_ (hA n))) (pow_le_pow_left₀ hB (le.trans le') n)
  rw [hParameter,mul_assoc X D.X₀,mul_comm _ (C _),coeff_C_mul,norm_mul]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul,pow_succ']
    exact mul_le_mul hM (hU n) (norm_nonneg _) hB

end
end Q484.JointCrystal.CurveBoxShort

