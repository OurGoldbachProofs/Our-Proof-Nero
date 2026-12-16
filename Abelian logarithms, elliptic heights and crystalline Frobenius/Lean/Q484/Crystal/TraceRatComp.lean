import Q484.Crystal.TraceGeometricLaws
import Q484.Crystal.TraceRationalFinite

namespace Q484.Crystal
open WeierstrassCurve.Affine

variable {L : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  {V : WeierstrassCurve.Affine L} [V.IsElliptic]

theorem trace_rational_comp (φ ψ : AddMonoid.End V.Point)
    (hφ : TraceRationalMap φ) (hψ : TraceRationalMap ψ)
    (two : Function.Surjective (fun P : V.Point => (2 : ℕ) • P)) :
    TraceRationalMap (φ * ψ) := by
  classical
  by_cases h : φ = 0
  · subst φ
    rw [zero_mul]
    exact hφ
  by_cases k : ψ = 0
  · subst ψ
    rw [mul_zero]
    exact hψ
  have hfinφ := trace_rational_finite φ hφ h two
  have hfinψ := trace_rational_finite ψ hψ k two
  obtain ⟨A⟩ := trace_atlas V
  obtain ⟨f,hf⟩ := (trace_rational_map_iff A A φ).mp hφ
  obtain ⟨g,hg⟩ := (trace_rational_map_iff A A ψ).mp hψ
  obtain ⟨P,Q,_,ev⟩ := trace_formula_exists A (φ.comp ψ) (g.comp f)
    (trace_formula_compose A A ψ φ g f hg hf)
  exact ⟨P,Q,ev⟩

end Q484.Crystal
