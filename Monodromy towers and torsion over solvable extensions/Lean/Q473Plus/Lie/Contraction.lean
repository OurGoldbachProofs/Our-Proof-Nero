import Q473Plus.Lie.Newton

namespace Q473Plus.Lie

open Filter Topology

theorem stable_split {X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] [IsUltrametricDist Y]
    (D : X → X →+ Y) (E : X → Y →+ Z) (P : Y →+ X) (Q : Z →+ Y) (x : X)
    {a b q : ℝ} (hb : 0 ≤ b) (margin : b ^ 2 * a ≤ q)
    (pbound : ∀ w, ‖P w‖ ≤ b * ‖w‖) (qbound : ∀ z, ‖Q z‖ ≤ b * ‖z‖)
    (dvar : ∀ y v, ‖D y v - D x v‖ ≤ dist y x * ‖v‖)
    (evar : ∀ y w, ‖E y w - E x w‖ ≤ dist y x * ‖w‖)
    (initial : ∀ w, ‖D x (P w) + Q (E x w) - w‖ ≤ q * ‖w‖)
    (y : X) (hy : dist y x ≤ b * a) (w : Y) :
    ‖D y (P w) + Q (E y w) - w‖ ≤ q * ‖w‖ := by
  have h : dist y x * b ≤ q := calc
    _ ≤ b*a*b := mul_le_mul_of_nonneg_right hy hb
    _ = b^2*a := by ring
    _ ≤ q := margin
  have add {u v : Y} (hu : ‖u‖ ≤ q * ‖w‖) (hv : ‖v‖ ≤ q * ‖w‖) :
      ‖u + v‖ ≤ q * ‖w‖ := by
    have hh := IsUltrametricDist.dist_triangle_max (u+v) u 0
    rw [dist_zero_right, dist_zero_right, dist_eq_norm, add_sub_cancel_left] at hh
    exact hh.trans (max_le hv hu)
  rw [show D y (P w) + Q (E y w) - w =
      (D x (P w) + Q (E x w) - w) + ((D y (P w) - D x (P w)) +
      Q (E y w - E x w)) by rw [map_sub]; abel]
  refine add (initial w) (add ?_ ?_)
  · refine (dvar y _).trans ((mul_le_mul_of_nonneg_left (pbound w) dist_nonneg).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  · refine (qbound _).trans ((mul_le_mul_of_nonneg_left (evar y w) hb).trans ?_)
    rw [← mul_assoc, mul_comm b]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

theorem solve_quadratic {X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [AddCommGroup Z] [IsUltrametricDist X] [IsUltrametricDist Y] [CompleteSpace X]
    (F : X → Y) (D : X → X →+ Y) (E : X → Y →+ Z)
    (P : Y →+ X) (Q : Z →+ Y) (quad : X → Y) (x : X)
    {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) (hq' : q < 1)
    (margin : b ^ 2 * a ≤ q) (base : ‖F x‖ ≤ a)
    (hf : Continuous F)
    (expansion : ∀ y v, F (y - v) = F y - D y v + quad v)
    (closed : ∀ y, E y (F y) = 0)
    (correction : ∀ w, ‖P w‖ ≤ b * ‖w‖)
    (quadratic : ∀ v, ‖quad v‖ ≤ ‖v‖ ^ 2)
    (split : ∀ y, dist y x ≤ b * a → ∀ w, ‖D y (P w) + Q (E y w) - w‖ ≤ q * ‖w‖) :
    ∃ y, dist y x ≤ b * a ∧ F y = 0 := by
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one hq hq'
  have mono : Antitone fun n : ℕ => q^n := fun _ _ h => pow_le_pow_of_le_one hq hq'.le h
  have hr : Antitone fun n : ℕ => b * a * q^n :=
    fun _ _ h => mul_le_mul_of_nonneg_left (mono h) (by positivity)
  have aux := newton_limit F P x _ hr (by simpa using lim.const_mul (b*a))
    (fun n => a * q^n) (by simpa using lim.const_mul a) hf (by simpa using base)
  suffices h : ∃ y, dist y x ≤ b*a*q^0 ∧ F y = 0 by simpa using h
  apply aux
  intro n y hy hw
  simp only [pow_zero, mul_one] at hy
  rw [dist_zero_right] at hw
  have small := (correction (F y)).trans (mul_le_mul_of_nonneg_left hw hb)
  constructor
  · rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, mul_assoc]
    exact small
  · have hsplit := split y hy (F y)
    rw [closed, map_zero, add_zero, ← norm_neg, neg_sub] at hsplit
    have hqv : ‖quad (P (F y))‖ ≤ q * ‖F y‖ := by
      calc
        _ ≤ ‖P (F y)‖ ^ 2 := quadratic _
        _ ≤ (b * ‖F y‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (correction _) _
        _ = b^2 * ‖F y‖ * ‖F y‖ := by ring
        _ ≤ q * ‖F y‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact (mul_le_mul_of_nonneg_left (hw.trans (mul_le_of_le_one_right ha
            (pow_le_one₀ hq hq'.le))) (sq_nonneg b)).trans margin
    rw [expansion]
    refine (IsUltrametricDist.dist_triangle_max _ (F y - D y (P (F y))) _).trans ?_
    rw [dist_zero_right, dist_eq_norm, add_sub_cancel_left]
    exact (max_le hqv hsplit).trans ((mul_le_mul_of_nonneg_left hw hq).trans
      (by rw [pow_succ]; exact le_of_eq (by ring)))

end Q473Plus.Lie
