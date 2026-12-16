import Q484.Mixed.NormalizedLog

namespace Q484.Height
open Filter Topology NormedSpace
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

noncomputable def bernardiLogValue (f : ℚ_[p]ˣ →* Multiplicative ℚ_[p]) (x : ℚ_[p]) :
    ℚ_[p] := if h : x = 0 then 0 else (f (Units.mk0 x h)).toAdd

theorem bernardiLogValue_mul (f : ℚ_[p]ˣ →* Multiplicative ℚ_[p]) (x y : ℚ_[p])
    (hx : x ≠ 0) (hy : y ≠ 0) :
    bernardiLogValue f (x*y) = bernardiLogValue f x + bernardiLogValue f y := by
  simp only [bernardiLogValue, dite_eq_right (mul_ne_zero hx hy), dite_eq_right hx, dite_eq_right hy]
  rw [show Units.mk0 (x*y) (mul_ne_zero hx hy) = Units.mk0 x hx * Units.mk0 y hy by
    apply Units.ext; rfl, map_mul]
  rfl

theorem bernardiLogValue_normalized (f : ℚ_[p]ˣ →* Multiplicative ℚ_[p])
    (hf : ∀ᶠ d : ℚ_[p] in 𝓝 0, ∀ (x : ℚ_[p]ˣ) (z : ℤ),
      (x : ℚ_[p]) = (p : ℚ_[p])^z * exp d → f x = Multiplicative.ofAdd d) :
    bernardiLogValue f p = 0 ∧ ∀ᶠ d : ℚ_[p] in 𝓝 0, bernardiLogValue f (exp d) = d := by
  constructor
  · have hp : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
    rw [bernardiLogValue, dite_eq_right hp, hf.self_of_nhds _ 1 (by simp)]
    rfl
  · have hc := Q484.Mixed.padic_exp_continuousAt p ℚ_[p]
    have hn : ∀ᶠ d : ℚ_[p] in 𝓝 0, exp d ≠ 0 :=
      hc.eventually_ne (by simp)
    filter_upwards [hf,hn] with d h hd
    rw [bernardiLogValue, dite_eq_right hd, h _ 0 (by simp)]
    rfl

end Q484.Height
