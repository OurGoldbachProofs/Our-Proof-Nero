import Q484.Crystal.TraceRationalPullback
import Q484.Crystal.TraceNoFiniteOrigin
import Q484.Crystal.TraceOriginRegular
import Q484.Crystal.TraceAtlasChord

namespace Q484.Crystal
open Filter WeierstrassCurve.Affine

set_option maxHeartbeats 750000 in
theorem trace_origin_pole {L : Type*} [Field L] [IsAlgClosed L] [Infinite L] [DecidableEq L]
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]
    (A : TraceAtlas V) (B : TraceAtlas W) (φ : V.Point →+ W.Point) [Finite φ.ker]
    (pull : W.FunctionField →ₐ[L] V.FunctionField)
    (hom : ∀ p z, A.τ p (pull z) = pull (B.τ (φ p) z))
    (eval : ∀ᶠ p in cofinite,
      (A.F p (pull (traceGenericX W))).coeff 0 = affineCoords W (φ p) false ∧
      (A.F p (pull (traceGenericY W))).coeff 0 = affineCoords W (φ p) true) :
    (A.F 0 (pull (traceGenericX W))).order < 0 := by
  have inf : Infinite V.Point := infinite_affine_points V
  let x := pull (traceGenericX W)
  let y := pull (traceGenericY W)
  let f := (A.F 0).comp pull
  by_contra! ox
  have oy : 0 ≤ (A.F 0 y).order := by
    apply trace_origin_regular W _ _ _ ox
    have he := (equation_iff ..).mp (trace_generic_nonsingular W).1
    have t := congrArg f he
    simp only [WeierstrassCurve.map,map_add,map_mul,map_pow,f.commutes] at t
    exact t
  have h := (trace_kernel_cofinite φ).eventually (trace_no_two_torsion W ((A.F 0 x).coeff 0))
  obtain ⟨P,⟨hx,hy⟩,⟨hr,hs⟩,hn⟩ :=
    (eval.and (((A.regular x).and (A.regular y)).and h)).exists
  have hc (Q : W.Point) (hne : Q ≠ 0) :
      chordEquations (W.map (algebraMap L V.FunctionField)) x y
        (algebraMap L V.FunctionField (affineCoords W Q false))
        (algebraMap L V.FunctionField (affineCoords W Q true))
        (pull (B.τ Q (traceGenericX W))) (pull (B.τ Q (traceGenericY W))) := by
    cases Q with
    | zero => exact (hne rfl).elim
    | some a b hab => exact trace_map_chord W pull _ _ _ _ a b (trace_atlas_chord B a b hab)
  have chord := hc (φ P) hn.1
  rw [← hom,← hom] at chord
  have eq (w : V.FunctionField) : A.F 0 (A.τ P w) = A.F P w := by
    rw [A.translate,zero_add]
  exact hn.2.2 (trace_no_finite_origin W (A.F 0) x y _ _ _ _ ox oy
    (by rw [eq]; exact hr) (by rw [eq]; exact hs) (Ne.symm hn.2.1)
    (by rw [eq]; exact hx) (by rw [eq]; exact hy) chord)

end Q484.Crystal
