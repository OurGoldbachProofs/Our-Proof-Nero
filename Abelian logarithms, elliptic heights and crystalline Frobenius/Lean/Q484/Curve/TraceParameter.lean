import Q484.Curve.EllipticParameter

namespace Q484.Curve
open Q484.Geometry
noncomputable section

variable {D k A : Type*} [Field D] [CharZero D] [DecidableEq D]
  [NontriviallyNormedField k] [CharZero k] [AddCommGroup A]

local notation "EPoints" => WeierstrassCurve.Affine.Point (descentCurve D)

def insertTracePoint : EPoints →+ geometricTrace EPoints where
  toFun x := geometricTraceEquiv.symm (fun _ => x)
  map_zero' := map_zero geometricTraceEquiv.symm
  map_add' x y := map_add geometricTraceEquiv.symm (fun _ => x) (fun _ => y)

theorem insertTracePoint_coord (x : EPoints) (j : Fin 4) :
    (insertTracePoint x).val j.succ = x :=
  congrFun (geometricTraceEquiv.apply_symm_apply (fun _ => x)) j

theorem log_of_trace_coordinates (p : ℕ) (ι : D →+* k)
    (e : A ≃+ geometricTrace EPoints) (logA : A →+ (Fin 4 → k))
    (T : (Fin 4 → k) ≃ₗ[k] (Fin 4 → k))
    (hn : ∀ (x : A) (j : Fin 4), ParameterLimit (K := k) p
      (ι ∘ ellipticParameter) ((e x).val j.succ) (T (logA x) j)) :
    ∃ logE : EPoints →+ k,
      (∀ x, ParameterLimit (K := k) p (ι ∘ ellipticParameter) x (logE x)) ∧
      ∀ x, T (logA x) = traceLog logE (e x) := by
  let logE : EPoints →+ k :=
    { toFun := fun x => T (logA (e.symm (insertTracePoint x))) 0
      map_zero' := by simp
      map_add' := by intro x y; simp }
  have h (x : EPoints) : ParameterLimit (K := k) p (ι ∘ ellipticParameter) x (logE x) := by
    have h0 := hn (e.symm (insertTracePoint x)) 0
    rw [e.apply_symm_apply,insertTracePoint_coord] at h0
    exact h0
  refine ⟨logE,h,?_⟩
  intro x
  funext j
  exact parameterLimit_unique (K := k) p _ _ (hn x j) (h _)

end
end Q484.Curve
