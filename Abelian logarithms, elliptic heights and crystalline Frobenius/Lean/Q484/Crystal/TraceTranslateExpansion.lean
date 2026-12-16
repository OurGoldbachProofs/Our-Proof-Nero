import Q484.Crystal.TraceExpansionPoint

namespace Q484.Crystal
open WeierstrassCurve.Affine

variable {L U : Type*} [Field L] [Field U] [Algebra L U] [DecidableEq U]

def traceTranslateAgrees (V : WeierstrassCurve.Affine L)
    (F : V.Point → U →ₐ[L] LaurentSeries L) (u v : U)
    (hp : (V.map (algebraMap L U)).toAffine.Nonsingular u v) : Prop :=
  ∀ x y : L, ∀ h : V.Nonsingular x y,
    ∃ hq : (V.map (algebraMap L U)).toAffine.Nonsingular (algebraMap L U x) (algebraMap L U y),
    ∀ b : Bool, F (Point.some x y h) (if b then v else u) =
      F 0 (affineCoords (V.map (algebraMap L U))
        (Point.some u v hp + Point.some _ _ hq) b)

theorem trace_translate_expansion (V : WeierstrassCurve.Affine L)
    (F : V.Point → U →ₐ[L] LaurentSeries L) (u v : U)
    (hp : (V.map (algebraMap L U)).toAffine.Nonsingular u v)
    (ou : (F 0 u).order = -2) (ov : (F 0 v).order = -3)
    (agrees : traceTranslateAgrees V F u v hp) :
    ∀ x y : L, ∀ h : V.Nonsingular x y,
      traceExpansion (F (Point.some x y h) u) x ∧ traceExpansion (F (Point.some x y h) v) y := by
  intro x y h
  obtain ⟨hq, eq⟩ := agrees x y h
  have hn : u ≠ algebraMap L U x := by
    intro e
    have he : algebraMap L U x ∈ traceRegular (fun _ : Unit => F 0) ∅ :=
      Subalgebra.algebraMap_mem _ _
    have ho : 0 ≤ (F 0 (algebraMap L U x)).order := he () (by simp)
    rw [e] at ou
    omega
  obtain ⟨r,s,hr,add,c⟩ := chord_sum_affine hp hq hn
  have eu := eq false
  have ev := eq true
  rw [add] at eu ev
  change F (Point.some x y h) u = F 0 r at eu
  change F (Point.some x y h) v = F 0 s at ev
  rw [eu,ev]
  exact trace_expansion_chord V (F 0) u v x y r s ou ov hp.1 h.1 hr.1 c

end Q484.Crystal
