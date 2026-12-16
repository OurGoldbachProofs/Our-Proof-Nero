import Q484.Tensor.ProjectionPlanar

namespace Q484.Perimeter
open Q484.Tensor Q484.Spectral

theorem width_increment {s t : Set (ℝ × ℝ)} (hs : s.Finite) (hn : s.Nonempty)
    (ht : t.Finite) (hst : s ⊆ t) (x : ℝ × ℝ) (θ : ℝ) :
    width (insert x t) θ - width t θ ≤ width (insert x s) θ - width s θ := by
  have hu : sSup (proj θ '' s) ≤ sSup (proj θ '' t) :=
    csSup_le (hn.image _) fun _ hy =>
      le_csSup (ht.image _).bddAbove (Set.image_mono hst hy)
  have hl : sInf (proj θ '' t) ≤ sInf (proj θ '' s) :=
    le_csInf (hn.image _) fun _ hy =>
      csInf_le (ht.image _).bddBelow (Set.image_mono hst hy)
  have top (p q r : ℝ) (h : q ≤ r) : max p r - r ≤ max p q - q := by
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left p q]) (by linarith [le_max_right p q])
  have bot (p q r : ℝ) (h : q ≤ r) : min p r - r ≤ min p q - q := by
    rw [le_sub_iff_add_le]
    exact le_min (by linarith [min_le_left p r]) (by linarith [min_le_right p r])
  unfold width
  rw [proj_sup_insert t ht (hn.mono hst), proj_inf_insert t ht (hn.mono hst),
    proj_sup_insert s hs hn, proj_inf_insert s hs hn]
  linarith only [top (proj θ x) _ _ hu, bot (proj θ x) _ _ hl]

theorem perimeter_increment {s t : Set (ℝ × ℝ)} (hs : s.Finite) (hn : s.Nonempty)
    (ht : t.Finite) (hst : s ⊆ t) (x : ℝ × ℝ) :
    δ (insert x t) - δ t ≤ δ (insert x s) - δ s := by
  have h := intervalIntegral.integral_mono_on Real.pi_pos.le
    ((width_integrable _ (ht.insert x)).sub (width_integrable _ ht))
    ((width_integrable _ (hs.insert x)).sub (width_integrable _ hs))
    (fun θ _ => width_increment hs hn ht hst x θ)
  rw [intervalIntegral.integral_sub (width_integrable _ (ht.insert x)) (width_integrable _ ht),
    intervalIntegral.integral_sub (width_integrable _ (hs.insert x)) (width_integrable _ hs)] at h
  unfold δ
  linarith only [h]

theorem quad_bound (a b x y : ℝ × ℝ) :
    δ {x,y,a,b} ≤ δ {x,a,b} + δ {y,a,b} - δ {a,b} := by
  have h := perimeter_increment (s := {a,b}) (t := {y,a,b})
    (by simp) (Set.insert_nonempty _ _) (by simp) (Set.subset_insert _ _) x
  linarith only [h]

end Q484.Perimeter
