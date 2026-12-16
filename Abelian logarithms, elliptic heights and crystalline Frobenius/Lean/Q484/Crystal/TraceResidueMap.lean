import Q484.Crystal.TraceChangeResidue

namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
noncomputable section

variable {B L k : Type*} [CommRing B] [Field L] [Field k]
    (i : B →+* L) (r : B →+* k)

theorem TracePointResidue.unique {W : WeierstrassCurve L} {D : WeierstrassCurve k}
    {u v : W.toAffine.Point → D.toAffine.Point}
    (hu : TracePointResidue i r W D u) (hv : TracePointResidue i r W D v) : u = v := by
  funext P
  cases P with
  | zero => exact hu.origin.trans hv.origin.symm
  | some x y hp =>
    by_cases h : ∃ a b : B, i a = x ∧ i b = y
    · obtain ⟨a,b,rfl,rfl⟩ := h
      obtain ⟨_,he⟩ := hu.integral a b hp
      obtain ⟨_,hf⟩ := hv.integral a b hp
      exact he.trans hf.symm
    · exact (hu.nonintegral x y hp h).trans (hv.nonintegral x y hp h).symm

variable (hi : Function.Injective i) (E : WeierstrassCurve B) [(E.map r).IsElliptic]

include hi in
theorem trace_residue_nonsingular (a b : B)
    (h : (E.map i).toAffine.Nonsingular (i a) (i b)) :
    (E.map r).toAffine.Nonsingular (r a) (r b) := by
  have e : E.toAffine.Equation a b := by
    rw [equation_iff]
    apply hi
    have t := h.1
    rw [equation_iff] at t
    simpa only [map_add,map_mul,map_pow,WeierstrassCurve.map] using t
  apply equation_iff_nonsingular.mp
  rw [equation_iff] at e ⊢
  simpa only [map_add,map_mul,map_pow,WeierstrassCurve.map] using congrArg r e

include hi in
theorem trace_residue_exists_unique :
    ∃! red, TracePointResidue i r (E.map i) (E.map r) red := by
  classical
  let red : (E.map i).toAffine.Point → (E.map r).toAffine.Point
    | .zero => .zero
    | .some x y h =>
      if e : ∃ a b : B, i a = x ∧ i b = y then
        .some _ _ (trace_residue_nonsingular i r hi E e.choose e.choose_spec.choose
          (by rw [e.choose_spec.choose_spec.2,e.choose_spec.choose_spec.1]; exact h))
      else .zero
  have hr : TracePointResidue i r (E.map i) (E.map r) red := by
    constructor
    · rfl
    · intro x y h hn
      simp only [red, dite_eq_right hn]
    · intro a b h
      refine ⟨trace_residue_nonsingular i r hi E a b h, ?_⟩
      have e : ∃ c d : B, i c = i a ∧ i d = i b := ⟨a,b,rfl,rfl⟩
      simp only [red,dite_eq_left e,Point.some.injEq]
      exact ⟨congrArg r (hi e.choose_spec.choose_spec.1),
        congrArg r (hi e.choose_spec.choose_spec.2)⟩
  exact ⟨red,hr,fun _ h => TracePointResidue.unique i r h hr⟩

def traceResidueMap (V : ValuationSubring L) (W : WeierstrassCurve V)
    [(W.map (residue V)).IsElliptic] :=
  (trace_residue_exists_unique V.toSubring.subtype (residue V) Subtype.val_injective W).exists.choose

theorem traceResidueMap_spec (V : ValuationSubring L) (W : WeierstrassCurve V)
    [(W.map (residue V)).IsElliptic] :
    TracePointResidue V.toSubring.subtype (residue V) (W.map V.toSubring.subtype)
      (W.map (residue V)) (traceResidueMap V W) :=
  (trace_residue_exists_unique V.toSubring.subtype (residue V) Subtype.val_injective W).exists.choose_spec

end
end Q484.Crystal

