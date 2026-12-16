import Q484.TraceFull.FloorScale
import Q484.Scales.Absorption

namespace Q484.TraceNext
open Q484.Scales Q484.TraceFull Filter Asymptotics

private theorem liftSlackPow {A X R : ℝ} (hx : 1 ≤ X) (ha : A ≤ X) (hr : 6 ≤ R) :
    ((2:ℝ)^A)^4 * (2:ℝ)^(-(X*R)) ≤ (2:ℝ)^(-X)/2 := by
  have h₂ : (0:ℝ) < 2 := by norm_num
  rw [le_div_iff₀ h₂, ← Real.rpow_mul_natCast h₂.le, ← Real.rpow_add h₂,
    ← Real.rpow_add_one h₂.ne']
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith only [ha,hx,mul_le_mul_of_nonneg_left hr (zero_le_one.trans hx)]

theorem liftSlack {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {a z E : ℝ} (ha : 0 < a) (hz : 41 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E) :
    ∀ᶠ i in atTop, ∀ target : Option ℝ,
      let m := M i
      let R₁ := smoothR m
      let P := (m:ℝ)*(D i)^(2*a)
      let Q := target.elim (m:ℝ) (fun _ => P)
      let x := target.elim ((2:ℝ)^(-2*P))
        (fun t => (2:ℝ)^(-(P*R₁^(max (E+3) t + 2 + 1))))
      let z' := target.elim ((2:ℝ)^(-P*R₁)) (fun _ => x)
      let cap := (2:ℝ)^(Q*R₁^z)
      cap^4 * (2:ℝ)^(-(P*R₁^(target.elim 2 (fun t => max (E+3) t + 4)))) ≤ z'/2 := by
  have h := floor_scale hm hd hr hl
  have ha' : 0 < 2*a := by positivity
  filter_upwards [hm.eventually (eventually_ge_atTop 1), floor_compare hd,
    (smooth_top.comp hm).eventually (eventually_ge_atTop 6),
    h.absorb 1 1 0 z ha'] with i hm1 hf hr6 hs
  intro target
  let R := smoothR (M i)
  let P := (M i:ℝ)*(D i)^(2*a)
  have hm' : 1 ≤ (M i:ℝ) := by exact_mod_cast hm1
  have hr' : 6 ≤ R := hr6
  have hr1 : 1 ≤ R := by linarith only [hr']
  have hp : 1 ≤ P := one_le_mul_of_one_le_of_one_le hm'
    (Real.one_le_rpow (hf.1.trans hf.2.1) ha'.le)
  have hp0 := zero_le_one.trans hp
  cases target with
  | none =>
    simp only [Real.rpow_zero, mul_one, one_mul] at hs
    have hR : R^z ≤ (D i)^(2*a) :=
      hs.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hf.2.1 ha'.le)
    have hA : (M i:ℝ)*R^z ≤ P := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)
    change ((2:ℝ)^((M i:ℝ)*R^z))^4 * (2:ℝ)^(-(P*R^(2:ℝ))) ≤ (2:ℝ)^(-P*R)/2
    rw [Real.rpow_two, sq, ← mul_assoc P, neg_mul]
    exact liftSlackPow (hp.trans (le_mul_of_one_le_right hp0 hr1))
      (hA.trans (le_mul_of_one_le_right hp0 hr1)) hr'
  | some t =>
    let u := max (E+3) t + 2 + 1
    have hu : z ≤ u := by unfold u; linarith only [hz,hE,le_max_left (E+3) t]
    have hX : 1 ≤ P*R^u := one_le_mul_of_one_le_of_one_le hp
      (Real.one_le_rpow hr1 (by linarith only [hz,hu]))
    have hA := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 hu) hp0
    change ((2:ℝ)^(P*R^z))^4 * (2:ℝ)^(-(P*R^(max (E+3) t + 4))) ≤ (2:ℝ)^(-(P*R^u))/2
    rw [show max (E+3) t + 4 = u+1 by unfold u; ring,
      Real.rpow_add (zero_lt_one.trans_le hr1), Real.rpow_one, ← mul_assoc P]
    exact liftSlackPow hX hA hr'

end Q484.TraceNext
