import Q484.Stopping.SelectedNodeBudget

namespace Q484.JointCrystal
open Q484.Scales Q484.Tensor Filter
open scoped Classical
set_option maxHeartbeats 2400000

theorem curveBoxProduct {κ : Type} [Fintype κ] {k b d : ℕ} {j : ℕ → ℕ}
    (hd : 0 < d) (hk : 0 < k) (hb : b = 100*d*k)
    (hj : ∀ᶠ n in atTop, j n < d) :
    ∀ᶠ n in atTop,
      let D := degree b n (j n)
      ∀ {w : ℕ} (A : Matrix κ (Fin w) ℤ) (B : Matrix (Fin w) κ ℤ),
        w ≤ d → B * A = 1 →
        (∀ i y, |A y i| ≤ (2:ℤ)^Scales.count b n (j n)) →
        ∀ e : Fin d ≃ κ, let x := fun i y => A (e y) i
          (∀ i, x i ≠ 0) ∧ ∀ t : ℕ, D ≤ t →
          (D:ℝ)^((1:ℝ)/2 + 2*(1/(b:ℝ))*k*w) * (∏ i, ‖x i‖) ≤ t := by
  have hb' : 0 < b := by rw [hb]; positivity
  have small := height_littleO hb' hj
  filter_upwards [(degree_top_stages hb' hj).eventually (eventually_ge_atTop 1),
    small.bound (by positivity : (0:ℝ) < 1/(4*(d:ℝ)))] with n hD hlog
  intro D w A B hw' hBA hA e x
  have hx : ∀ i, x i ≠ 0 := by
    intro i hi
    have hz (y : κ) : A y i = 0 := by
      obtain ⟨z,rfl⟩ := e.surjective y
      exact congrFun hi z
    have hg := congrArg (fun M : Matrix (Fin w) (Fin w) ℤ => M i i) hBA
    simp [Matrix.mul_apply, hz] at hg
  refine ⟨hx,?_⟩
  intro t ht
  have hmax (i : Fin w) : ‖x i‖ ≤ (2:ℝ)^Scales.count b n (j n) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro y
    rw [Int.norm_eq_abs]
    exact_mod_cast hA i (e y)
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D from hD)
  have hbcast : (b:ℝ) = 100*d*k := by exact_mod_cast hb
  rw [hbcast]
  apply test_product_budget hd hk hw' x hx (B := (2:ℝ)^Scales.count b n (j n)) (by positivity) hmax hD' (by exact_mod_cast ht)
  change ‖Real.log ((2:ℝ)^Scales.count b n (j n))‖ ≤ 1/(4*(d:ℝ))*‖Real.log (D:ℝ)‖ at hlog
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hD')] at hlog
  exact (le_abs_self _).trans hlog

end Q484.JointCrystal


