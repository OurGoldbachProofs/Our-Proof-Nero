import Q484.JointCrystal.CurveBoxShiftChart

namespace Q484.JointCrystal

theorem curveBoxShiftUniform {A D G : Type*} [AddCommGroup A]
    [AddCommGroup D] [AddCommGroup G] (a b : A) (ha : a ≠ 0) (hb : b ≠ 0) (ne : a ≠ b) (op : a ≠ -b)
    (f : A → D → G)
    (add : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b →
      ∀ z w, f a z + f b w = f (a+b) (z+w)) :
    ∃! e : D →+ G, ∀ a, a ≠ 0 → ∀ z, f a z = f a 0 + e z := by
  obtain ⟨e,h⟩ := curveBoxShiftChart _ _ _ (add a b ha hb ne op)
  refine ⟨e,?_,?_⟩
  · intro t ht
    by_cases h₁ : a = t
    · subst t
      exact fun z => (h z).1
    by_cases h₂ : a = -t
    · refine curveBoxShiftChartTransfer e (f b) (f t) (f (b+t))
        (fun z => (h z).2.1) (add b t hb ht ?_ ?_)
      · exact fun eq => op (by rw [eq,h₂])
      · exact fun eq => ne (h₂.trans eq.symm)
    exact curveBoxShiftChartTransfer e (f a) (f t) (f (a+t))
      (fun z => (h z).1) (add a t ha ht h₁ h₂)
  · intro g hg
    ext z
    exact add_left_cancel ((hg a ha z).symm.trans (h z).1)

end Q484.JointCrystal
