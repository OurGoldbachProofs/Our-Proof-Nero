import LebRecipAnalytic
import LebRecipUpper
import LebRecipFirst
import LebRecipSecond
import LebReflectMassUpper
open Real MeasureTheory Filter
open scoped Real BigOperators
noncomputable section
namespace Leb
variable {n : ℕ}

theorem reciprocal_error_B {B V : ℝ} (hn : 20 ≤ n) (hv : 0 ≤ V)
    (hB : B ≤ 1600*n) (h : (1-r n^(2*n-2))*V ≤ B) :
    V - 3200/(n:ℝ)^18 ≤ B := by
  have h20 : 20 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hb := (recip_radius hn).2.2.2
  have hm : r n^(2*n-2) ≤ 1/2 := by
    apply hb.trans
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h19 : (n:ℝ) ≤ (n:ℝ)^19 :=
      le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hV : V ≤ 3200*n := by nlinarith [mul_le_mul_of_nonneg_right hm hv]
  have e := mul_le_mul hb hV hv (by positivity)
  rw [show 1/(n:ℝ)^19 * (3200*n) = 3200/(n:ℝ)^18 by field_simp] at e
  linarith

theorem reciprocal_product_of_first {x : Fin n → ℝ} (hn : 20 ≤ n) (hx : Interior x)
    (hi : integral x ≤ 100*log n) (t : ℝ)
    (first : ‖(1-((r n:ℂ)*cis t)^2)*F x ((r n:ℂ)*cis t)‖/π -
      6*massA x * r n^(2*n-2)/(1-r n) ≤ smoothA x t) :
    √2 / π * r n * |sin t| - 10000/(n:ℝ)^8 ≤ √(smoothA x t * smoothB x t) := by
  obtain ⟨hr,ht,_,hb⟩ := recip_radius hn
  have hn' : 2 ≤ n := by omega
  obtain ⟨ma,ax,bx⟩ := smooth_upper_of_mass hn (massA_upper hn' hx) (massB_upper hn' hx) hi t
  let z := (r n:ℂ)*cis t
  have hz : ‖z‖ < 1 := by
    unfold z
    rw [norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    unfold cis
    rw [Complex.norm_exp_ofReal_mul_I, mul_one]; exact ht
  have hF := norm_pos_iff.mpr (F_ne x hz)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : 0 < (n:ℝ) := by linarith
  refine reciprocal_sqrt (U := ‖(1-z^2)*F x z‖/π) (V := ‖1-z^2‖/(2*π*‖F x z‖))
    hn1 (smoothA_nonneg x hr ht t) (smoothB_nonneg x hr ht t) ax bx
    (by positivity) (by positivity) ?_ (reciprocal_error_B hn (by positivity) bx ?_) ?_
  · apply le_trans _ first
    apply sub_le_sub_left
    calc
      _ = 6*(massA x/(1-r n))*r n^(2*n-2) := by ring
      _ ≤ 6*(1600*n)*(1/(n:ℝ)^19) := mul_le_mul (by linarith) hb (by positivity) (by positivity)
      _ = _ := by field_simp; norm_num
  · rw [← mul_div_assoc]
    exact reciprocal_B hx hn' hr ht t
  · rw [norm_mul]
    have hsq := pow_le_pow_left₀ (by positivity) (reciprocal_trig (r n) t hr.le) 2
    change (2*r n*|sin t|)^2 ≤ ‖1-z^2‖^2 at hsq
    simp only [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
#print axioms reciprocal_product_of_first
theorem smooth_product : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ,
    Interior x → integral x ≤ 100*Real.log n → ∀ θ : ℝ,
    Real.sqrt 2 / Real.pi * r n * |Real.sin θ| - C / (n:ℝ)^8 ≤
      Real.sqrt (smoothA x θ * smoothB x θ) := by
  refine ⟨10000,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (20:ℕ)] with n hn x hx hi θ
  obtain ⟨hr,ht,_⟩ := recip_radius hn
  exact reciprocal_product_of_first hn hx hi θ (first_bound hx (by omega) hr ht θ)
#print axioms smooth_product
end Leb
