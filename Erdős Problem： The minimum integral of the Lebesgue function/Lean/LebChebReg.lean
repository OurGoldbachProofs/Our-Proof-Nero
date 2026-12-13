import LebChebRegMono
import LebChebRegPrim
import LebChebRegBound
import LebChebRegLog
open MeasureTheory Set intervalIntegral Real
namespace Leb
theorem mono_bound {f g : ℝ → ℝ} {a b D E : ℝ} (hab : a < b) (hd : 0 ≤ D)
    (hm : MonotoneOn f (Ioo a b)) (hb : ∀ x ∈ Ioo a b, |f x| ≤ D)
    (hg : Continuous g) (hp : ∀ x, |∫ t in (0:ℝ)..x, g t| ≤ E) :
    IntervalIntegrable f volume a b ∧ |∫ x in a..b, f x * g x| ≤ 6 * D * E := by
  let w := fun x => if x ≤ a then 0 else if b ≤ x then 2 * D else f x + D
  have wa : w a = 0 := by simp [w]
  have wb : w b = 2 * D := by simp [w,not_le.mpr hab]
  have mw : MonotoneOn w (Icc a b) := by
    intro x hx y hy xy
    have fx : x ∈ Ioo a b → -D ≤ f x ∧ f x ≤ D := fun h => abs_le.mp (hb x h)
    have fy : y ∈ Ioo a b → -D ≤ f y ∧ f y ≤ D := fun h => abs_le.mp (hb y h)
    have rel : x ∈ Ioo a b → y ∈ Ioo a b → f x ≤ f y := fun u v => hm u v xy
    simp only [mem_Ioo] at fx fy rel
    unfold w
    split_ifs <;> grind
  have hw : IntervalIntegrable w volume a b := MonotoneOn.intervalIntegrable (by rwa [uIcc_of_le hab.le])
  have eq : EqOn (fun x => w x - D) f (Ioo a b) := by
    intro x hx
    simp [w,not_le.mpr hx.1,not_le.mpr hx.2]
  have hf : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      (hw.sub (intervalIntegrable_const (c := D)))).congr_fun eq measurableSet_Ioo
  refine ⟨hf,?_⟩
  obtain ⟨z,_,hz⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn
    hab.le (le_of_eq wa.symm) mw (hg.intervalIntegrable a b)
  have bound (x : ℝ) : |∫ t in x..b, g t| ≤ 2*E := by
    rw [eq_sub_of_add_eq' (integral_add_adjacent_intervals (hg.intervalIntegrable 0 x) (hg.intervalIntegrable x b))]
    exact (abs_sub _ _).trans (by linarith [hp b,hp x])
  have h : (∫ x in a..b, f x * g x) = ∫ x in a..b, w x * g x - D * g x := by
    apply integral_congr_uIoo
    rw [uIoo_of_lt hab]
    intro x hx
    dsimp only
    rw [← sub_mul,show w x - D = f x from eq hx]
  rw [h,intervalIntegral.integral_sub (hw.mul_continuousOn hg.continuousOn)
    (show IntervalIntegrable (fun t => D * g t) volume a b from (continuous_const.mul hg).intervalIntegrable a b),hz,wb,intervalIntegral.integral_const_mul]
  apply (abs_sub _ _).trans
  simp only [abs_mul,abs_of_nonneg hd,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left (bound z) hd,mul_le_mul_of_nonneg_left (bound a) hd]

private theorem reg_weight (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) (hθ : 0 < θ) (hp : θ < π) :
    IntervalIntegrable (fun t => sin t / |cos t-cos θ| - 1 / |t-θ|) volume 0 π ∧
    |∫ t in (0:ℝ)..π, (sin t / |cos t-cos θ| - 1 / |t-θ|) * (|cos (n*t)| - 2/π)| ≤
      12 * (π / sin θ) * (2*π/n) := by
  let f := fun t => sin t / |cos t-cos θ| - 1 / |t-θ|
  let g := fun t : ℝ => |cos (n*t)| - 2/π
  have c : Continuous g := by unfold g; fun_prop
  have h := sin_pos_of_pos_of_lt_pi hθ hp
  have d : 0 ≤ π / sin θ := by positivity
  have b : ∀ t ∈ Ioo 0 π, |f t| ≤ π / sin θ :=
    fun _ ht => (le_div_iff₀ h).mpr (reg_bound hθ hp ht.1 ht.2)
  have p : ∀ x, |∫ t in (0:ℝ)..x, g t| ≤ 2*π/n := centered_cos_primitive_bound n hn
  obtain ⟨i,u⟩ := mono_bound (f := f) hθ d (reg_mono θ hθ hp)
    (fun t ht => b t ⟨ht.1,ht.2.trans hp⟩) c p
  obtain ⟨j,v⟩ := mono_bound (f := fun t => - f t) hp d
    (fun _ hx _ hy le => neg_le_neg (reg_anti θ hθ hp hx hy le))
    (fun t ht => by rw [abs_neg]; exact b t ⟨hθ.trans ht.1,ht.2⟩) c p
  have k : IntervalIntegrable f volume θ π := by simpa only [Pi.neg_def, neg_neg] using j.neg
  refine ⟨i.trans k,?_⟩
  simp only [neg_mul,intervalIntegral.integral_neg,abs_neg] at v
  change |∫ t in (0:ℝ)..π, f t * g t| ≤ _
  rw [← integral_add_adjacent_intervals (i.mul_continuousOn c.continuousOn) (k.mul_continuousOn c.continuousOn)]
  exact (abs_add_le _ _).trans (by linarith)

theorem reg_integrable (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (hp : θ < π) :
    IntervalIntegrable (fun t => |cos (n*t)| * (sin t / |cos t-cos θ| - 1 / |t-θ|)) volume 0 π :=
  (reg_weight 1 le_rfl θ hθ hp).1.continuousOn_mul (by fun_prop)

theorem reg_error : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 1 ≤ n → ∀ θ : ℝ, 0 < θ → θ < π →
    abs ((∫ t in (0:ℝ)..π, |cos (n*t)| * (sin t / |cos t-cos θ| - 1 / |t-θ|))+(2/π)*Real.log (θ*(π-θ))) * sin θ ≤ B/n := by
  refine ⟨24*π^2,by positivity,?_⟩
  intro n hn θ hθ hp
  obtain ⟨i,u⟩ := reg_weight n hn θ hθ hp
  have h := sin_pos_of_pos_of_lt_pi hθ hp
  simp_rw [mul_comm _ (|cos ((n:ℝ)*_)| - 2/π),sub_mul] at u
  rw [intervalIntegral.integral_sub (reg_integrable n θ hθ hp) (i.const_mul _),
    intervalIntegral.integral_const_mul,reg_log θ hθ hp i,mul_neg,sub_neg_eq_add] at u
  apply (mul_le_mul_of_nonneg_right u h.le).trans
  have nn : (0:ℝ) < n := by positivity
  field_simp
  exact le_of_eq (by ring)
#print axioms reg_error
end Leb
