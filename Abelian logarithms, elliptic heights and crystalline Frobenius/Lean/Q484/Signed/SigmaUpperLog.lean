import Q484.Height.BernardiUpper

namespace Q484.Signed
open Q484.Height Q484.Mixed Filter Topology NormedSpace
open scoped Classical

theorem bernardiUpperLog_mul {K : Type} [Field K] (g : Kˣ →* Multiplicative K)
    (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    bernardiUpperLog g (x*y) = bernardiUpperLog g x + bernardiUpperLog g y := by
  simp only [bernardiUpperLog, dite_eq_right (mul_ne_zero hx hy), dite_eq_right hx, dite_eq_right hy]
  rw [show Units.mk0 (x*y) (mul_ne_zero hx hy) = Units.mk0 x hx * Units.mk0 y hy by
    apply Units.ext; rfl, map_mul]
  rfl

theorem bernardiUpperLog_exp (p : ℕ) [Fact p.Prime] {K : Type} [NontriviallyNormedField K]
    [NormedAlgebra ℚ_[p] K] [CharZero K] [CompleteSpace K]
    (g : Kˣ →* Multiplicative K) (hg : NormalizedLog p (RingHom.id K) g) :
    ∀ᶠ d : K in 𝓝 0, bernardiUpperLog g (exp d) = d := by
  have hn : ∀ᶠ d : K in 𝓝 0, exp d ≠ 0 :=
    (padic_exp_continuousAt p K).eventually_ne (by simp)
  unfold NormalizedLog at hg
  filter_upwards [hg,hn] with d h hd
  rw [bernardiUpperLog, dite_eq_right hd, h _ 0 (by simp)]
  rfl

end Q484.Signed
