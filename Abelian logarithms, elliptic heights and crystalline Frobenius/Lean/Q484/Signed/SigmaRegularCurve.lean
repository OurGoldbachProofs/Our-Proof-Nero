import Q484.Crystal.TraceAffineConstant
import Q484.Crystal.TraceLocalDenominator

namespace Q484.Signed
open PowerSeries Q484.Crystal

variable {K U P V : Type*} [Field K] [Field U] [Algebra K U]

private theorem sigma_laurent_regular (w : LaurentSeries K) (b : PowerSeries K)
    (he : algebraMap (PowerSeries K) (LaurentSeries K) b =
      algebraMap (PowerSeries K) (LaurentSeries K) (X ^ 2) * w)
    (hb : X ^ 2 ∣ b) : 0 ≤ w.order := by
  obtain ⟨g, rfl⟩ := hb
  rw [map_mul] at he
  have hn : algebraMap (PowerSeries K) (LaurentSeries K) (X ^ 2) ≠ 0 := by
    intro hz
    exact pow_ne_zero 2 (PowerSeries.X_ne_zero (R := K))
      (IsFractionRing.injective (PowerSeries K) (LaurentSeries K) (hz.trans (map_zero _).symm))
  have hg : (g : LaurentSeries K) = w := mul_left_cancel₀ hn he
  by_contra! h
  have hz : w.coeff w.order = 0 := by
    rw [← hg, PowerSeries.coeff_coe]
    rw [← hg] at h
    simp [h]
  rw [HahnSeries.coeff_order_eq_zero.mp hz, HahnSeries.order_zero] at h
  exact lt_irrefl _ h

/-- Use the space of functions with poles of order at most two for V.
The map expand records the series after multiplication by the square
of a local parameter. -/
theorem sigma_regular_curve [Zero P] (E : WeierstrassCurve K)
    (F : P → U →ₐ[K] LaurentSeries K) (u v : U)
    (ou : (F 0 u).order = -2) (ov : (F 0 v).order = -3)
    (src : v^2 + algebraMap K U E.a₁*u*v + algebraMap K U E.a₃*v =
      u^3 + algebraMap K U E.a₂*u^2 + algebraMap K U E.a₄*u + algebraMap K U E.a₆)
    (affine : traceAffineValuations F (Algebra.adjoin K ({u,v} : Set U)))
    (ι : V → U) (hi : Function.Injective ι)
    (expand : V → P → PowerSeries K) (cst : K → V)
    (hc : ∀ c, ι (cst c) = algebraMap K U c)
    (he : ∀ x q, algebraMap (PowerSeries K) (LaurentSeries K) (expand x q) =
      algebraMap (PowerSeries K) (LaurentSeries K) (X ^ 2) * F q (ι x)) :
    ∀ x : V, (∀ q, X ^ 2 ∣ expand x q) → ∃ c, x = cst c := by
  intro x hx
  have hr (q : P) := sigma_laurent_regular _ _ (he x q) (hx q)
  have h : ∃ c, ι x = algebraMap K U c := by
    apply trace_affine_constant E (F 0) u v ou ov src (ι x) (hr 0)
    intro m hm
    obtain ⟨q, res, reg, val⟩ := affine m hm
    exact trace_local_denominator _ m (F q) res reg val _ (hr q)
  obtain ⟨c, h⟩ := h
  exact ⟨c, hi (h.trans (hc c).symm)⟩

end Q484.Signed

