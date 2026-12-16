import Q484.Curve.TraceParameter
import Q484.Geometry.AnalyticLog

namespace Q484.Curve
open Q484.Geometry Filter Topology
noncomputable section

variable {D k A : Type*} [Field D] [CharZero D] [DecidableEq D]
    [NontriviallyNormedField k] [CharZero k] [AddCommGroup A]

local notation "EPoints" => WeierstrassCurve.Affine.Point (descentCurve D)

def traceLogWitness (e : A ≃+ geometricTrace EPoints) (logE : EPoints →+ k) :
    A →+ (Fin 4 → k) := (traceLog logE).comp e.toAddMonoidHom

theorem traceLogWitness_limit (p : ℕ) (emb : D →+* k)
    (e : A ≃+ geometricTrace EPoints) (logE : EPoints →+ k)
    (h : ∀ x, ParameterLimit (K := k) p (emb ∘ ellipticParameter) x (logE x)) :
    ∀ x (j : Fin 4), ParameterLimit (K := k) p (emb ∘ ellipticParameter)
      ((e x).val j.succ) (LinearEquiv.refl k (Fin 4 → k) (traceLogWitness e logE x) j) :=
  fun x j => h ((e x).val j.succ)

theorem traceLogWitness_unique (p : ℕ) (emb : D →+* k)
    (e : A ≃+ geometricTrace EPoints) (logE : EPoints →+ k)
    (h : ∀ x, ParameterLimit (K := k) p (emb ∘ ellipticParameter) x (logE x))
    (logA : A →+ (Fin 4 → k)) (T : (Fin 4 → k) ≃ₗ[k] (Fin 4 → k))
    (hn : ∀ x (j : Fin 4), ParameterLimit (K := k) p (emb ∘ ellipticParameter)
      ((e x).val j.succ) (T (logA x) j)) :
    ∀ x, logA x = T.symm (traceLogWitness e logE x) := by
  intro x
  apply T.injective
  rw [T.apply_symm_apply]
  funext j
  exact parameterLimit_unique (K := k) p _ _ (hn x j) (h ((e x).val j.succ))

theorem traceLogWitness_iff (p : ℕ) (emb : D →+* k) (e : A ≃+ geometricTrace EPoints) :
    (∃ logA : A →+ (Fin 4 → k), ∃ T : (Fin 4 → k) ≃ₗ[k] (Fin 4 → k),
      ∀ x (j : Fin 4), ParameterLimit (K := k) p (emb ∘ ellipticParameter)
        ((e x).val j.succ) (T (logA x) j)) ↔
    ∃ logE : EPoints →+ k, ∀ x, ParameterLimit (K := k) p (emb ∘ ellipticParameter) x
      (logE x) := by
  constructor
  · rintro ⟨logA, T, hn⟩
    obtain ⟨logE, h, _⟩ := log_of_trace_coordinates p emb e logA T hn
    exact ⟨logE, h⟩
  · rintro ⟨logE, h⟩
    exact ⟨traceLogWitness e logE, LinearEquiv.refl k _, traceLogWitness_limit p emb e logE h⟩

theorem traceLogWitness_of_analytic [CompleteSpace k] [IsUltrametricDist k]
    (p : ℕ) (emb : D →+* k) (e : A ≃+ geometricTrace EPoints)
    (hp : 0 < p) (hc : ‖(p : k)‖ < 1) (integral : ∀ m : ℕ, ‖(m : k)‖ ≤ 1)
    (F : k × k → k) (ha : AnalyticAt k F 0) (h0 : F 0 = 0)
    (hd : ∀ z : k × k, fderiv k F 0 z = z.1 + z.2)
    (small : ∀ W ∈ 𝓝 (0 : k), ∃ U : AddSubgroup EPoints,
      (∀ x : EPoints, ∃ n : ℕ, 0 < n ∧ n • x ∈ U) ∧
      (∀ x ∈ U, emb (ellipticParameter x) ∈ W) ∧
      (∀ x ∈ U, ∀ y ∈ U, emb (ellipticParameter (x+y)) =
        F (emb (ellipticParameter x), emb (ellipticParameter y)))) :
    ∃ logA : A →+ (Fin 4 → k), ∃ T : (Fin 4 → k) ≃ₗ[k] (Fin 4 → k),
      ∀ x (j : Fin 4), ParameterLimit (K := k) p (emb ∘ ellipticParameter)
        ((e x).val j.succ) (T (logA x) j) := by
  exact (traceLogWitness_iff p emb e).mpr
    (logarithm_of_analytic_addition (K := k) _ p hp hc integral F ha h0 hd small)

end
end Q484.Curve
