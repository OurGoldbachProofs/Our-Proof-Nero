import Q484.Height.BernardiSumProduct

namespace Q484.Height

open WeierstrassCurve.Affine

variable {G : Type*} [AddCommGroup G] (W : WeierstrassCurve.Affine ℚ)
    (f : G →+ W.Point) (hf : Function.Injective f) (x y : G → ℚ)
    (hxy : ∀ A, A ≠ 0 → ∃ h : W.Nonsingular (x A) (y A), f A = Point.some _ _ h)
    {A B : G} (hA : A ≠ 0) (hB : B ≠ 0) (hne : A ≠ B) (hneg : A ≠ -B)

include hf hxy hA hB hne hneg

theorem bernardi_point_add :
    x A ≠ x B ∧
    x (A+B) = W.addX (x A) (x B) (W.slope (x A) (x B) (y A) (y B)) ∧
    x (A-B) = W.addX (x A) (x B) (W.slope (x A) (x B) (y A) (W.negY (x B) (y B))) := by
  obtain ⟨ha, ea⟩ := hxy A hA
  obtain ⟨hb, eb⟩ := hxy B hB
  have hx : x A ≠ x B := by
    intro h
    have he := (Point.X_eq_iff (h₁ := ha) (h₂ := hb)).mp h
    rw [← ea, ← eb, ← map_neg] at he
    exact he.elim (fun e => hne (hf e)) (fun e => hneg (hf e))
  refine ⟨hx, ?_, ?_⟩
  · obtain ⟨_, ep⟩ := hxy (A+B) (fun e => hneg (eq_neg_of_add_eq_zero_left e))
    have hn : ¬ (x A = x B ∧ y A = W.negY (x B) (y B)) := fun h => hx h.1
    rw [map_add, ea, eb, Point.add_some hn, Point.some.injEq] at ep
    exact ep.1.symm
  · obtain ⟨_, em⟩ := hxy (A-B) (sub_ne_zero.mpr hne)
    have hn : ¬ (x A = x B ∧ y A = W.negY (x B) (W.negY (x B) (y B))) :=
      fun h => hx h.1
    rw [map_sub, sub_eq_add_neg, ea, eb, Point.neg_some, Point.add_some hn,
      Point.some.injEq] at em
    exact em.1.symm

theorem bernardi_point_sum_product :
    x A ≠ x B ∧
    x (A+B) + x (A-B) =
      (2*x A*x B*(x A+x B) + W.b₂*x A*x B + W.b₄*(x A+x B) + W.b₆)/(x A-x B)^2 ∧
    x (A+B) * x (A-B) =
      ((x A)^2*(x B)^2 - W.b₄*x A*x B - W.b₆*(x A+x B) - W.b₈)/(x A-x B)^2 := by
  obtain ⟨hx, hp, hm⟩ := bernardi_point_add W f hf x y hxy hA hB hne hneg
  obtain ⟨ha, _⟩ := hxy A hA
  obtain ⟨hb, _⟩ := hxy B hB
  rw [hp, hm]
  exact ⟨hx, bernardi_addX_sum W ha.1 hb.1 hx, bernardi_addX_product W ha.1 hb.1 hx⟩

end Q484.Height
