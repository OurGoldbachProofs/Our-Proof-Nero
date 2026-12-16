import Q484.Crystal.TraceTwoAuto

namespace Q484.Crystal
open Filter MvPolynomial WeierstrassCurve.Affine

variable {L : Type*} [Field L] [DecidableEq L]
  {V W U : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic] [U.IsElliptic]

theorem trace_rational_between_zero (V W : WeierstrassCurve.Affine L)
    [V.IsElliptic] [W.IsElliptic] : TraceRationalMap (0 : V.Point →+ W.Point) := by
  refine ⟨fun _ => 0, fun _ => 1, Eventually.of_forall fun p b => ?_⟩
  rw [map_one,map_zero,zero_div]
  exact ⟨one_ne_zero,rfl⟩

variable [IsAlgClosed L] [Infinite L]

theorem trace_rational_between (φ : V.Point →+ W.Point) (ψ : W.Point →+ U.Point)
    [Finite φ.ker] [Finite ψ.ker] (hφ : TraceRationalMap φ) (hψ : TraceRationalMap ψ) :
    TraceRationalMap (ψ.comp φ) := by
  classical
  obtain ⟨A⟩ := trace_atlas V
  obtain ⟨B⟩ := trace_atlas W
  obtain ⟨D⟩ := trace_atlas U
  obtain ⟨f,hf⟩ := (trace_rational_map_iff A B φ).mp hφ
  obtain ⟨g,hg⟩ := (trace_rational_map_iff B D ψ).mp hψ
  obtain ⟨P,Q,_,ev⟩ := trace_formula_exists A (ψ.comp φ) (f.comp g)
    (trace_formula_compose A B φ ψ f g hf hg)
  exact ⟨P,Q,ev⟩

theorem trace_rational_between_auto (φ : V.Point →+ W.Point) (ψ : W.Point →+ U.Point)
    (hφ : TraceRationalMap φ) (hψ : TraceRationalMap ψ) :
    TraceRationalMap (ψ.comp φ) := by
  by_cases h : φ = 0
  · subst φ
    have e : ψ.comp (0 : V.Point →+ W.Point) = 0 :=
      AddMonoidHom.ext fun _ => map_zero ψ
    rw [e]
    exact trace_rational_between_zero V U
  by_cases k : ψ = 0
  · subst ψ
    have e : (0 : W.Point →+ U.Point).comp φ = 0 := AddMonoidHom.ext fun _ => rfl
    rw [e]
    exact trace_rational_between_zero V U
  have hfin := trace_rational_finite φ hφ h (trace_two_surjective_auto V)
  have kfin := trace_rational_finite ψ hψ k (trace_two_surjective_auto W)
  exact trace_rational_between φ ψ hφ hψ

end Q484.Crystal
