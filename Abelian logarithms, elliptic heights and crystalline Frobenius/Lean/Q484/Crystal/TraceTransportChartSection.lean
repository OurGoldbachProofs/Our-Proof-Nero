import Q484.Crystal.TraceTransportGraphBase

namespace Q484.Crystal
open TrivSqZeroExt KaehlerDifferential
universe u
variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
  [Module Aᵐᵒᵖ Ω[A⁄R]] [IsCentralScalar A Ω[A⁄R]] [IsScalarTower R Aᵐᵒᵖ Ω[A⁄R]]

noncomputable def traceChartSection (i : Bool) : A →ₐ[R] TrivSqZeroExt A Ω[A⁄R] :=
  if i then traceGraphAlg (D R A) else traceGraphAlg (0 : Derivation R A Ω[A⁄R])

@[simp] theorem trace_chart_fst (i : Bool) (a : A) :
    (traceChartSection R A i a).fst = a := by
  cases i <;> rfl

theorem trace_chart_diff {J : Type*} (I : Ideal A) (x : J → A)
    (hx : ∀ i j, x i - x j ∈ I) (i j : Bool × J) :
    traceChartSection R A i.1 (x i.2) - traceChartSection R A j.1 (x j.2) ∈
      splitIdeal I Ω[A⁄R] := by
  change (traceChartSection R A i.1 (x i.2)).fst -
    (traceChartSection R A j.1 (x j.2)).fst ∈ I
  rw [trace_chart_fst,trace_chart_fst]
  exact hx _ _

theorem trace_chart_tiny (x y : A) (a b : TrivSqZeroExt A Ω[A⁄R]) :
    (b * (traceChartSection R A true x - traceChartSection R A false x) -
      a * (traceChartSection R A true y - traceChartSection R A false y)).fst = 0 := by
  simp only [fst_sub,fst_mul,trace_chart_fst,sub_self,mul_zero]

theorem trace_chart_coord (x y u v a b : A) (i : Bool) :
    traceChartSection R A i (b*(u-x)-a*(v-y)) =
      traceChartSection R A i b * (traceChartSection R A i u - traceChartSection R A i x) -
      traceChartSection R A i a * (traceChartSection R A i v - traceChartSection R A i y) := by
  rw [map_sub,map_mul,map_mul,map_sub,map_sub]

end Q484.Crystal
