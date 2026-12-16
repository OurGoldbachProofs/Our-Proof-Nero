import Q484.Crystal.TraceAtlas
import Q484.Crystal.TraceOrderIndex

namespace Q484.Crystal
open WeierstrassCurve.Affine

variable {L : Type*} [Field L] [DecidableEq L]
    {V : WeierstrassCurve.Affine L} [V.IsElliptic] [DecidableEq V.FunctionField]

noncomputable def tracePoleFamily (A : TraceAtlas V) (I : AddSubgroup V.Point) :
    Option I → V.FunctionField
  | none => traceGenericY V
  | some i => A.τ (-(i : V.Point)) (traceGenericX V)

private theorem trace_pole_away (A : TraceAtlas V) (P : V.Point) (h : P ≠ 0) :
    0 ≤ (A.F P (traceGenericX V)).order ∧ 0 ≤ (A.F P (traceGenericY V)).order := by
  cases P with
  | zero => exact (h rfl).elim
  | some x y hp =>
    obtain ⟨hx,hy⟩ := A.expansion x y hp
    exact ⟨trace_expansion_regular _ _ hx, trace_expansion_regular _ _ hy⟩

theorem trace_pole_family_ne_zero (A : TraceAtlas V) (I : AddSubgroup V.Point)
    (j : Option I) : tracePoleFamily A I j ≠ 0 := by
  cases j with
  | none =>
    intro h
    change traceGenericY V = 0 at h
    have e := A.oy
    simp [h] at e
  | some i =>
    intro h
    change A.τ (-(i : V.Point)) (traceGenericX V) = 0 at h
    have hz := (A.τ (-(i : V.Point))).injective (h.trans (map_zero _).symm)
    have e := A.ox
    simp [hz] at e

theorem trace_pole_family_order (A : TraceAtlas V) (I : AddSubgroup V.Point)
    [DecidableEq I] (i : I) (j : Option I) :
    tracePoleIndex 0 i j ≤ (A.F i (tracePoleFamily A I j)).order ∧
      (tracePoleIndex 0 i j < 0 →
        (A.F i (tracePoleFamily A I j)).order = tracePoleIndex 0 i j) := by
  cases j with
  | none =>
    by_cases h : i = 0
    · subst i
      simp [tracePoleIndex,tracePoleFamily,A.oy]
    · have hi : (i : V.Point) ≠ 0 := fun e => h (Subtype.ext e)
      simpa [tracePoleIndex,tracePoleFamily,h] using (trace_pole_away A i hi).2
  | some k =>
    simp only [tracePoleFamily, A.translate]
    by_cases h : i = k
    · subst k
      simp [tracePoleIndex,A.ox]
    · have hi : (i : V.Point) + -(k : V.Point) ≠ 0 := by
        rw [← sub_eq_add_neg]
        exact sub_ne_zero.mpr (fun e => h (Subtype.ext e))
      simpa [tracePoleIndex,h] using (trace_pole_away A _ hi).1

end Q484.Crystal
