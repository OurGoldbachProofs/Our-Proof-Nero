import Q473Plus.Surface.BracketScale
import Q473Plus.Surface.Quadratic

namespace Q473Plus.Surface
open QuadraticAlgebra Q473Plus.Exact Q473Plus.Lie
variable {p : ℕ} [Fact p.Prime] {D : ℤ_[p]}

theorem square_layers (hp : 2 < p) (t c : ℤ_[p]) (hc : c ∣ t^2)
    (x : QuadraticAlgebra ℤ_[p] D 0) (hx : x.norm = 1)
    (unit : ∀ h : ℕ, IsUnit (x^(2^h)).re)
    (im : ∃ u, IsUnit u ∧ x.im = c*u) (r h : ℕ) :
    layer (matBracket ℤ_[p]) (scaledF D t c x.re x.im (p : ℤ_[p]) r) h =
      scaledF D t c (x^(2^h)).re (x^(2^h)).im (p : ℤ_[p]) (r*2^h) := by
  have h₂ : IsUnit (2 : ℤ_[p]) := by
    simpa using (unit_number (p := p) 2 (Nat.not_dvd_of_pos_of_lt (by decide) hp))
  have step (n : ℕ) : x^(2^(n+1)) = x^(2^n)*x^(2^n) := by
    rw [pow_succ,pow_mul,pow_two]
  have H := scaled_surface_layers D t c (p : ℤ_[p]) r
    (fun n => (x^(2^n)).re) (fun n => (x^(2^n)).im) h₂ hc
    (by simpa [norm_def,pow_two,mul_assoc] using hx) unit (by simpa using im)
    (by intro n; rw [step,re_mul]; ring)
    (by intro n; rw [step,im_mul]; ring) h
  simpa only [pow_zero,pow_one] using H

end Q473Plus.Surface
