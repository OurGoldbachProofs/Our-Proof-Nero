import Mathlib

namespace Q484.Signed

variable {L V : Type*} [Field L] [AddCommGroup V] [Module L V]

/-- The cup-product relation cancels the eta component in the
cohomology class of the second logarithmic derivative. -/
theorem sigma_class_constant {ω η xf : V} {l v μ n c : L}
    (hω : ω ≠ 0) (hp : l • xf = v • η + μ • ω) (hn : l * v = n)
    (hc : c • ω = (-2 * l ^ 2) • xf + (2 * n) • η) :
    c = -2 * l * μ := by
  have he : (c - -2 * l * μ) • ω = 0 := by
    rw [sub_smul, hc, ← hn, show -2 * l ^ 2 = (-2 * l) * l by ring,
      mul_smul (-2 * l) l xf, hp]
    module
  exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hω)

end Q484.Signed
