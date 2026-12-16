import Q484.Crystal.TraceLaurentMap

namespace Q484.Crystal

variable {L U : Type*} [Field L] [Field U] [Algebra L U]

theorem trace_constant_mem (K : Subfield L) (f : U →ₐ[L] LaurentSeries L)
    {a : L} (ha : a ∈ K) :
    f (algebraMap L U a) ∈ (traceLaurentMap K).fieldRange := by
  rw [f.commutes, LaurentSeries.algebraMap_apply]
  exact ⟨HahnSeries.C (⟨a, ha⟩ : K), traceLaurentMap_C K ⟨a, ha⟩⟩

theorem trace_ne_constant_of_order_ne_zero (f : U →ₐ[L] LaurentSeries L)
    {x : U} (hx : (f x).order ≠ 0) (a : L) : x ≠ algebraMap L U a := by
  have hn : f x ≠ 0 := by
    intro e
    exact hx (by rw [e, HahnSeries.order_zero])
  have hcoeff := HahnSeries.coeff_order_eq_zero.not.mpr hn
  intro he
  apply hcoeff
  generalize hi : (f x).order = i
  rw [he, f.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  exact HahnSeries.coeff_single_of_ne (by omega)

theorem trace_ne_constant (f : U →ₐ[L] LaurentSeries L)
    {x : U} (hx : (f x).order = -2) (a : L) : x ≠ algebraMap L U a :=
  trace_ne_constant_of_order_ne_zero f (by rw [hx]; decide) a

end Q484.Crystal
