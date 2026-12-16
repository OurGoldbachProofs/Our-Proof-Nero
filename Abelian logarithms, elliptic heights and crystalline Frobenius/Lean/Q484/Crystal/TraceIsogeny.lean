import Q484.Crystal.TraceLocalDenominator
import Q484.Crystal.TraceAffineConstant
import Q484.Crystal.TraceTwist
import Q484.Crystal.TraceRegular
import Q484.Crystal.TraceAffineShift

namespace Q484.Crystal
open WeierstrassCurve
variable {L U : Type*} [Field L] [Infinite L] [Field U] [Algebra L U]
theorem trace_isogeny_obstruction {P : Type*} [DecidableEq U] {k : Type*} [Field k] [Algebra k L] {p : ℕ} [Fact p.Prime] [CharP k p] {H : Type*} [Group H] [Fintype H]
    [MulSemiringAction H U] [SMulCommClass H L U]
    (K : Subfield L) (W : WeierstrassCurve L) [W.IsElliptic]
    (j : L) (hj : Transcendental k j) {n : ℕ} (hn : 0 < n) (tw : W.j ^ (p ^ n) = j)
    (sep : ∀ b ∈ K, IsSeparable (IntermediateField.adjoin k {j}) b)
    (F : P → U →ₐ[L] LaurentSeries L) (o : P) (kernel : H → P)
    (translate : ∀ a : H, ∀ z : U, F (kernel a) z = F o (a • z))

    (T : WeierstrassCurve K) (V : WeierstrassCurve L) (hV : V = T.map K.subtype)
    (x y u v : U)
    (affine : traceAffineValuations F (Algebra.adjoin L ({u,v} : Set U)))
    (inv : ∀ a : H, a • x = x ∧ a • y = y)
    (pole : ∀ q ∉ Set.range kernel, 0 ≤ (F q x).order ∧ 0 ≤ (F q y).order)
    (source : ∀ q ∉ Set.range kernel, ∀ a : H, 0 ≤ (F q (a • u)).order ∧ 0 ≤ (F q (a • v)).order)
    (ox : (F o x).order = -2) (oy : (F o y).order = -3)
    (ou : (F o u).order = -2) (ov : (F o v).order = -3)
    (h : y^2 + algebraMap L U W.a₁*x*y + algebraMap L U W.a₃*y =
      x^3 + algebraMap L U W.a₂*x^2 + algebraMap L U W.a₄*x + algebraMap L U W.a₆)
    (src : v^2 + algebraMap L U V.a₁*u*v + algebraMap L U V.a₃*v =
      u^3 + algebraMap L U V.a₂*u^2 + algebraMap L U V.a₄*u + algebraMap L U V.a₆)

    (z : -F o u / F o v = algebraMap (PowerSeries L) (LaurentSeries L) PowerSeries.X)
    (hp : WeierstrassCurve.Affine.Nonsingular (V.map (algebraMap L U)) u v)
    (shift : ∀ a : H, a ≠ 1 → traceAffineShift K (V.map (algebraMap L U)) u v hp a) :
    False := by
  have global (w : U) (hw : ∀ q, 0 ≤ (F q w).order) : ∃ b : L, w = algebraMap L U b := by
    apply trace_affine_constant V (F o) u v ou ov src w (hw o)
    intro m hm
    obtain ⟨q,hr,hq,hv⟩ := affine m hm
    exact trace_local_denominator _ m (F q) hr hq hv w (hw q)
  exact trace_twist_obstruction K W j hj hn tw sep (F o) (traceRegular F (Set.range kernel))
    (trace_regular F o kernel translate global) T V hV x y u v
    ⟨fun q hq => (pole q hq).1, fun a => (inv a).1⟩
    ⟨fun q hq => (pole q hq).2, fun a => (inv a).2⟩
    (fun a q hq => (source q hq a).1) (fun a q hq => (source q hq a).2)
    ox oy ou ov h src z (trace_affine_shift K _ (F o) u v hp ou shift)

end Q484.Crystal


