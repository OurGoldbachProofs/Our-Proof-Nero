import LebNearGridRatio
open Real intervalIntegral
noncomputable section
namespace Leb
variable {n : ℕ}

private theorem half_grid (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (∫ x in (0:ℝ)..π/2, |w x - b|) ≤ 1 - π/2*b + π*b^2 := by
  let d := π/2*b
  have hd : 0 ≤ d := by unfold d; positivity
  have hu : d ≤ π/2 := mul_le_of_le_one_right (by positivity) hb'
  have f : Continuous (fun x => |w x - b|) := by unfold w; fun_prop
  have z : Continuous (fun x => Real.sin x - b) := by fun_prop
  have e : (∫ x in (0:ℝ)..d, |w x - b|) ≤ (∫ x in (0:ℝ)..d, Real.sin x - b) + d*(2*b) := by
    have v := integral_mono_on (μ := MeasureTheory.volume) hd (f.intervalIntegrable _ _)
      ((z.add (continuous_const (y := 2*b))).intervalIntegrable _ _) (by
        intro x hx
        have a := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2,pi_pos])
        simp only [w,abs_of_nonneg a,Pi.add_apply]
        exact abs_le.mpr ⟨by linarith,by linarith⟩)
    simp only [Pi.add_apply] at v
    rw [integral_add (z.intervalIntegrable _ _) (intervalIntegrable_const),integral_const,
      smul_eq_mul,sub_zero] at v
    exact v
  have l : (∫ x in d..π/2, |w x - b|) ≤ (∫ x in d..π/2, Real.sin x - b) := by
    apply integral_mono_on hu (f.intervalIntegrable _ _) (z.intervalIntegrable _ _)
    intro x hx
    have low := Real.mul_le_sin (hd.trans hx.1) hx.2
    have h : b ≤ Real.sin x := by
      apply le_trans _ low
      rw [div_mul_eq_mul_div,le_div_iff₀ pi_pos]
      unfold d at hx
      linarith [hx.1]
    simp [w,abs_of_nonneg (hb.trans h),abs_of_nonneg (sub_nonneg.mpr h)]
  have c := add_le_add e l
  rw [integral_add_adjacent_intervals (f.intervalIntegrable _ _) (f.intervalIntegrable _ _),
      add_right_comm _ (d * (2*b)),integral_add_adjacent_intervals (z.intervalIntegrable _ _)
      (z.intervalIntegrable _ _),integral_sub (Real.continuous_sin.intervalIntegrable _ _)
      intervalIntegrable_const, integral_sin,integral_const,smul_eq_mul,cos_zero,cos_pi_div_two] at c
  unfold d at c
  linarith

private theorem full_grid (b s : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (∫ x in (0:ℝ)..π, |w (x+s) - b|) ≤ 2-π*b+2*π*b^2 := by
  let f := fun x => |w x - b|
  have cf : Continuous f := by unfold f w; fun_prop
  have per : Function.Periodic f π := by intro x; simp [f,w,Real.sin_add_pi]
  have h := integral_comp_add_right (a:=0) (b:=π) f s
  rw [zero_add,add_comm π s,per.intervalIntegral_add_eq s 0,zero_add] at h
  rw [h,← integral_add_adjacent_intervals (cf.intervalIntegrable 0 (π/2)) (cf.intervalIntegrable _ π)]
  have h2 := integral_comp_sub_left (a:=0) (b:=π/2) f π
  simp only [sub_zero, show π - π/2 = π/2 by ring] at h2
  have eq : (fun x => f (π-x)) = f := by ext x; simp [f,w,Real.sin_pi_sub]
  rw [eq] at h2
  rw [← h2]
  unfold f
  linarith [half_grid b hb hb']


private theorem midpoint_grid (hn : 0 < n) (b s : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (∑ j : Fin n, |w (angle n j+s) - b|) / n ≤ 2/π - b + 2*b^2 + π/n := by
  let f := fun x => |w (x+s) - b|
  let d := π / n
  let l := fun i : ℕ => (i : ℝ) * d
  let m := fun i : ℕ => ((i : ℝ)+1/2)*π/n
  have cf : Continuous f := by unfold f w; fun_prop
  have hd : 0 < d := by unfold d; positivity
  have step (i : ℕ) : l (i+1) = l i + d := by unfold l; push_cast; ring
  have mid (i : ℕ) : m i = l i + d/2 := by unfold m l d; ring
  have e (i : ℕ) : d * (f (m i) - d) ≤ ∫ x in l i..l (i+1), f x := by
    have g : (∫ _ in l i..l (i+1), (f (m i) - d)) ≤ ∫ x in l i..l (i+1), f x := by
      apply integral_mono_on (by rw [step]; linarith) intervalIntegrable_const
        (cf.intervalIntegrable _ _)
      intro x hx
      rw [Set.mem_Icc,step] at hx
      have h1 : |m i+s-(x+s)| ≤ d := by rw [mid]; exact abs_le.mpr ⟨by linarith,by linarith⟩
      have h2 : |w (m i+s)-w (x+s)| ≤ d :=
        (abs_abs_sub_abs_le_abs_sub _ _).trans ((Real.abs_sin_sub_sin_le _ _).trans h1)
      have h3 := (abs_abs_sub_abs_le_abs_sub (w (m i+s)-b) (w (x+s)-b))
      rw [sub_sub_sub_cancel_right] at h3
      unfold f
      linarith [(abs_le.mp (h3.trans h2)).2]
    rw [integral_const,smul_eq_mul,show l (i+1)-l i = d by rw [step]; ring] at g
    exact g
  have h := Finset.sum_le_sum (s:=Finset.range n) (fun i _ => e i)
  have last : l n = π := by unfold l d; field_simp
  rw [sum_integral_adjacent_intervals (a:=l) (fun _ _ => cf.intervalIntegrable _ _),
    last,show l 0 = 0 by simp [l],← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  have bound := h.trans (full_grid b s hb hb')
  change (∑ j : Fin n, f (m j.val)) / n ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun j => f (m j))]
  unfold d at bound
  apply (mul_le_mul_iff_right₀ Real.pi_pos).mp
  convert add_le_add_left bound (π*(π/n)) using 1 <;> field_simp <;> ring

theorem grid_upper (hn : 2 ≤ n) (t : ℝ) :
    reflected (zeros n) t ≤ (2*(2/π - a t) + 2*π/n + 4*(a t)^2) * |Real.sin (n*t)| := by
  have pos : 0 < n := by omega
  have b0 : 0 ≤ a t := abs_nonneg _
  have b1 : a t ≤ 1 := Real.abs_sin_le_one _
  have arc (j : Fin n) : Real.arccos (zeros n j) = angle n j := by
    have h : (j.val:ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    apply Real.arccos_cos
    · unfold angle; positivity
    · unfold angle
      rw [div_le_iff₀ (by positivity : (0:ℝ) < n),mul_comm π]
      exact mul_le_mul_of_nonneg_right (by linarith) pi_pos.le
  have sym (x : ℝ) : w (-x + t/2) = w (x + -(t/2)) := by
    rw [show -x+t/2 = -(x + -(t/2)) by ring]; simp only [w,Real.sin_neg,abs_neg]
  unfold reflected
  simp only [zeros_quotient_grid pos,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  rw [← Finset.sum_mul,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,phi,ite_true,Bool.false_eq_true,ite_false,arc,sym]
  rw [Finset.sum_add_distrib,← mul_div_assoc,mul_comm _ |Real.sin (n*t)|,mul_div_assoc,mul_comm |Real.sin (n*t)|]
  rw [add_div]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (add_le_add (midpoint_grid pos (a t) (t/2) b0 b1) (midpoint_grid pos (a t) (-(t/2)) b0 b1)).trans
  exact le_of_eq (by ring)

#print axioms grid_upper
end Leb
