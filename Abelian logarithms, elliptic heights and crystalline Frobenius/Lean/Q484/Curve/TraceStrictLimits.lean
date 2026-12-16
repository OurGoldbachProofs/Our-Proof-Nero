import Q484.Curve.TraceLogWitness
import Q484.Curve.SchemeStrict

namespace Q484.Curve
open Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section

variable {D k A : Type} [Field D] [CharZero D] [DecidableEq D]
  [NontriviallyNormedField k] [CharZero k] [AddCommGroup A]

local notation "EPoints" => WeierstrassCurve.Affine.Point (descentCurve D)

theorem traceStrict_of_coordinate_limits (p : ℕ) (emb : D →+* k)
    (e : A ≃+ geometricTrace EPoints) (Γ : AddSubgroup A)
    (strict : ∀ logE : EPoints →+ k,
      (∀ x, ParameterLimit (K := k) p (emb ∘ ellipticParameter) x (logE x)) →
        divisionSet Γ ⊂ logPreimage Γ (traceLogWitness e logE) k)
    (logA : A →+ (Fin 4 → k)) (T : (Fin 4 → k) ≃ₗ[k] (Fin 4 → k))
    (hn : ∀ x (j : Fin 4), ParameterLimit (K := k) p (emb ∘ ellipticParameter)
      ((e x).val j.succ) (T (logA x) j)) :
    divisionSet Γ ⊂ logPreimage Γ logA k := by
  obtain ⟨logE,h,hT⟩ := log_of_trace_coordinates p emb e logA T hn
  have he : Γ.map (AddEquiv.refl A).toAddMonoidHom = Γ := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · exact fun hx => ⟨x,hx,rfl⟩
  exact scheme_strict (AddEquiv.refl A) Γ Γ he logA (traceLogWitness e logE)
    T hT (strict logE h)

end
end Q484.Curve
