import Q484.Crystal.TraceTransportIntegralExpand

namespace Q484.Crystal
open MvPowerSeries
variable {σ R K : Type*} [CommRing R] [Fintype σ] [NormedField K]
    [CompleteSpace K] [IsUltrametricDist K]
    (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1)
noncomputable section

def traceIntegralConstant : MvPowerSeries σ R →+* traceTransportBall K where
  toFun x := ⟨f (constantCoeff x),hf _⟩
  map_zero' := Subtype.ext (by change f (constantCoeff (0 : MvPowerSeries σ R)) = 0; rw [map_zero,map_zero])
  map_one' := Subtype.ext (by change f (constantCoeff (1 : MvPowerSeries σ R)) = 1; rw [map_one,map_one])
  map_add' x y := Subtype.ext (by change f (constantCoeff (x+y)) = f (constantCoeff x)+f (constantCoeff y); rw [map_add,map_add])
  map_mul' x y := Subtype.ext (by
    change f (constantCoeff (x * y)) = (f (constantCoeff x)) * (f (constantCoeff y))
    rw [map_mul, map_mul])

theorem trace_integral_constant_fixed (q : ℕ) (hq : q ≠ 0) :
    (traceIntegralConstant (σ := σ) f hf).comp (expand q hq).toRingHom =
      traceIntegralConstant f hf := by
  apply RingHom.ext
  intro x
  apply Subtype.ext
  exact congrArg f (constantCoeff_expand q hq x)

variable (t : σ → K) (ht : ∀ i, ‖t i‖ < 1) (q : ℕ) (hq : q ≠ 0)

def traceIntegralOrbit (n : ℕ) : MvPowerSeries σ R →+* traceTransportBall K :=
  traceIntegralEval f hf (fun i => t i^(q^n)) (trace_integral_eval_pow_lt t ht (q^n) (pow_ne_zero n hq))

theorem trace_integral_orbit_step (n : ℕ) :
    (traceIntegralOrbit f hf t ht q hq n).comp (expand q hq).toRingHom =
      traceIntegralOrbit f hf t ht q hq (n+1) := by
  apply RingHom.ext
  intro x
  refine (trace_integral_eval_expand f hf _ (trace_integral_eval_pow_lt t ht (q^n)
    (pow_ne_zero n hq)) q hq x).trans ?_
  apply Subtype.ext
  rw [trace_integral_eval_coe]
  change _ = traceTransportValue (fun i => t i^(q^(n+1))) (MvPowerSeries.map f x)
  simp only [pow_succ q n,pow_mul]

theorem trace_integral_constant_matrix (F : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ R)) :
    (F.map (traceIntegralConstant f hf)).map (traceTransportBall K).subtype =
      (F.map (MvPowerSeries.map f)).map constantCoeff := by
  apply Matrix.ext
  intro i j
  change f (constantCoeff (F i j)) = constantCoeff (MvPowerSeries.map f (F i j))
  rw [constantCoeff_map]

end
end Q484.Crystal

