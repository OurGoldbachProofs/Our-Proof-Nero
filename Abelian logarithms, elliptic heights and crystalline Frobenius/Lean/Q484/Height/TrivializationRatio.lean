import Q484.Height.BaerDifference

namespace Q484.Height

variable {A H L : Type} [AddCommGroup A] [AddCommGroup H] [Field L]
  (N : ℕ) (s : H →+ A)
  (ψ : nPullback N s ≃+ (A × Additive Lˣ))

/-- Translation by a torsion point fixes the second member of the
pullback. The coordinate of (a,0) is the quotient of the two coordinates. -/
theorem trivialization_ratio (a : killedBy N A) (x : nPullback N s) :
    (ψ (pullbackSection N s a).val).2.toMul =
      (ψ (x + (pullbackSection N s a).val)).2.toMul / (ψ x).2.toMul := by
  rw [map_add, Prod.snd_add]
  change _ = (ψ x).2.toMul * (ψ (pullbackSection N s a).val).2.toMul / (ψ x).2.toMul
  rw [mul_div_cancel_left]

/-- When the frame is r(Nx)/g(x), the coordinate of a fixed vector
is proportional to g(x). This gives the inverse of g(x)/g(x+a). -/
theorem inverse_frame_ratio (a : killedBy N A) (x : nPullback N s)
    (g : A → Lˣ) (c : Lˣ)
    (first : (ψ x).2.toMul = c * g x.val.1)
    (second : (ψ (x + (pullbackSection N s a).val)).2.toMul =
      c * g (x.val.1 + a.val))
    (w : killedBy N (Additive Lˣ))
    (milne : w.val.toMul = g x.val.1 / g (x.val.1 + a.val)) :
    (ψ (pullbackSection N s a).val).2 = -w.val := by
  apply Additive.toMul.injective
  change _ = w.val.toMul⁻¹
  rw [trivialization_ratio N s ψ a x, first, second, milne, inv_div, mul_div_mul_left_eq_div]

/-- For the dual frame the quotient is reversed. -/
theorem direct_frame_ratio (a : killedBy N A) (x : nPullback N s)
    (g : A → Lˣ) (c : Lˣ)
    (first : (ψ x).2.toMul = c / g x.val.1)
    (second : (ψ (x + (pullbackSection N s a).val)).2.toMul =
      c / g (x.val.1 + a.val))
    (w : killedBy N (Additive Lˣ))
    (milne : w.val.toMul = g x.val.1 / g (x.val.1 + a.val)) :
    (ψ (pullbackSection N s a).val).2 = w.val := by
  apply Additive.toMul.injective
  rw [trivialization_ratio N s ψ a x, first, second, milne, div_div_div_cancel_left]

end Q484.Height
