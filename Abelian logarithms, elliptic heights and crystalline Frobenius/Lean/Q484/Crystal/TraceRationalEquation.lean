import Q484.Crystal.TraceFunctionGerm

namespace Q484.Crystal
open Filter

theorem trace_rational_equation {P L U : Type*} [Infinite P] [Field L] [Field U]
    [Algebra L U] (V : WeierstrassCurve L) (F : P → U →ₐ[L] LaurentSeries L)
    (hreg : ∀ z, ∀ᶠ p in cofinite, 0 ≤ (F p z).order) (x y : U)
    (he : ∀ᶠ p in cofinite,
      (F p y).coeff 0 ^ 2 + V.a₁ * (F p x).coeff 0 * (F p y).coeff 0 +
        V.a₃ * (F p y).coeff 0 =
      (F p x).coeff 0 ^ 3 + V.a₂ * (F p x).coeff 0 ^ 2 +
        V.a₄ * (F p x).coeff 0 + V.a₆) :
    y^2 + algebraMap L U V.a₁*x*y + algebraMap L U V.a₃*y =
      x^3 + algebraMap L U V.a₂*x^2 + algebraMap L U V.a₄*x + algebraMap L U V.a₆ := by
  let g := trace_function_germ F hreg
  let ev (z : U) (p : P) := (F p z).coeff 0
  have value (z : U) : g z = (ev z : Germ (cofinite : Filter P) L) := rfl
  have scalar (a : L) : ev (algebraMap L U a) = fun _ => a := by
    funext p
    unfold ev
    rw [(F p).commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    simp
  apply trace_germ_hom_injective g
  simp only [map_add, map_mul, map_pow]
  simp only [value, scalar, ← Germ.coe_pow,
    ← Germ.coe_mul, ← Germ.coe_add]
  apply Germ.coe_eq.mpr
  exact he

end Q484.Crystal
