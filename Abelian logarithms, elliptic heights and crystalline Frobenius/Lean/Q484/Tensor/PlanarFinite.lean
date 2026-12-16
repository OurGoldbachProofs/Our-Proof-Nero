import Q484.Tensor.PlanarWidth

namespace Q484.Tensor

private theorem pair_span (x y : ℝ) : max x y - min x y = |x-y| := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]

theorem width_pair (a b : ℝ × ℝ) (θ : ℝ) :
    width {a,b} θ = |proj θ a - proj θ b| := by
  rw [width, proj_sup_insert {b} (by simp) (Set.singleton_nonempty _) a,
    proj_inf_insert {b} (by simp) (Set.singleton_nonempty _) a]
  simp only [Set.image_singleton, csSup_singleton, csInf_singleton]
  exact pair_span _ _

private theorem triple_span (x y z : ℝ) :
    max x (max y z) - min x (min y z) = (|x-y| + |y-z| + |z-x|)/2 := by
  rcases le_total y z with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    rcases le_total x y with h' | h'
    · rw [max_eq_right (h'.trans h), min_eq_left h', abs_of_nonpos (sub_nonpos.mpr h'),
        abs_of_nonneg (sub_nonneg.mpr (h'.trans h))]
      ring
    · rw [min_eq_right h', abs_of_nonneg (sub_nonneg.mpr h')]
      rcases le_total x z with e | e
      · rw [max_eq_right e, abs_of_nonneg (sub_nonneg.mpr e)]; ring
      · rw [max_eq_left e, abs_of_nonpos (sub_nonpos.mpr e)]; ring
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    rcases le_total x z with h' | h'
    · rw [max_eq_right (h'.trans h), min_eq_left h', abs_of_nonpos (sub_nonpos.mpr (h'.trans h)),
        abs_of_nonneg (sub_nonneg.mpr h')]
      ring
    · rw [min_eq_right h', abs_of_nonpos (sub_nonpos.mpr h')]
      rcases le_total x y with e | e
      · rw [max_eq_right e, abs_of_nonpos (sub_nonpos.mpr e)]; ring
      · rw [max_eq_left e, abs_of_nonneg (sub_nonneg.mpr e)]; ring

theorem width_triple (a b c : ℝ × ℝ) (θ : ℝ) :
    width {a,b,c} θ =
      (|proj θ a - proj θ b| + |proj θ b - proj θ c| + |proj θ c - proj θ a|)/2 := by
  rw [width, proj_sup_insert {b,c} (by simp) (Set.insert_nonempty _ _) a,
    proj_inf_insert {b,c} (by simp) (Set.insert_nonempty _ _) a,
    proj_sup_insert {c} (by simp) (Set.singleton_nonempty _) b,
    proj_inf_insert {c} (by simp) (Set.singleton_nonempty _) b]
  simp only [Set.image_singleton, csSup_singleton, csInf_singleton]
  exact triple_span _ _ _

private theorem width_quad_formula (a b c d : ℝ × ℝ) (θ : ℝ) :
    width {a,b,c,d} θ = max (proj θ a) (max (proj θ b) (max (proj θ c) (proj θ d))) -
      min (proj θ a) (min (proj θ b) (min (proj θ c) (proj θ d))) := by
  rw [width, proj_sup_insert {b,c,d} (by simp) (Set.insert_nonempty _ _) a,
    proj_inf_insert {b,c,d} (by simp) (Set.insert_nonempty _ _) a,
    proj_sup_insert {c,d} (by simp) (Set.insert_nonempty _ _) b,
    proj_inf_insert {c,d} (by simp) (Set.insert_nonempty _ _) b,
    proj_sup_insert {d} (by simp) (Set.singleton_nonempty _) c,
    proj_inf_insert {d} (by simp) (Set.singleton_nonempty _) c]
  simp only [Set.image_singleton, csSup_singleton, csInf_singleton]

theorem width_quad_lower (a b c d : ℝ × ℝ) (θ : ℝ) :
    |proj θ b - proj θ c| ≤ width {a,b,c,d} θ := by
  rw [width_quad_formula, ← pair_span]
  apply sub_le_sub
  · refine le_trans ?_ (le_max_right _ _)
    exact max_le_max le_rfl (le_max_left _ _)
  · refine le_trans (min_le_right _ _) ?_
    exact min_le_min le_rfl (min_le_left _ _)

private theorem prepend_span (x y lo hi : ℝ) (hl : lo ≤ y) (hh : y ≤ hi) :
    max x hi - min x lo ≤ |x-y| + (hi-lo) := by
  have h := le_abs_self (x-y)
  have h' := neg_le_abs (x-y)
  rw [max_def, min_def]
  split_ifs <;> linarith

theorem width_quad_upper (a b c d : ℝ × ℝ) (θ : ℝ) :
    width {a,b,c,d} θ ≤
      |proj θ a - proj θ b| + |proj θ b - proj θ c| + |proj θ c - proj θ d| := by
  rw [width_quad_formula, add_assoc]
  refine le_trans (prepend_span (proj θ a) (proj θ b) _ _
    (min_le_left _ _) (le_max_left _ _)) ?_
  refine add_le_add le_rfl ?_
  rw [← pair_span (proj θ c) (proj θ d)]
  exact prepend_span _ _ _ _ (min_le_left _ _) (le_max_left _ _)

end Q484.Tensor

