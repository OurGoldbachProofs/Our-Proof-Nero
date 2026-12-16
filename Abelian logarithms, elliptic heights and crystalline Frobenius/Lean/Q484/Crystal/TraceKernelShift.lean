import Q484.Crystal.TraceAffineShift

namespace Q484.Crystal
open WeierstrassCurve WeierstrassCurve.Affine
variable {L U : Type*} [Field L] [Field U] [Algebra L U]

theorem trace_source_nonsingular (V : WeierstrassCurve L) [V.IsElliptic] (u v : U)
    (src : v^2 + algebraMap L U V.a₁*u*v + algebraMap L U V.a₃*v =
      u^3 + algebraMap L U V.a₂*u^2 + algebraMap L U V.a₄*u + algebraMap L U V.a₆) :
    Affine.Nonsingular (V.map (algebraMap L U)) u v := by
  apply equation_iff_nonsingular.mp
  rw [equation_iff]
  exact src

def traceKernelPoint (V : WeierstrassCurve L) (U : Type*) [Field U] [Algebra L U] :
    V.toAffine.Point → (V.map (algebraMap L U)).toAffine.Point
  | .zero => .zero
  | .some x y h => .some _ _ ((V.toAffine.map_nonsingular
      (algebraMap L U).injective x y).mpr h)

theorem trace_kernel_shift {H : Type*} [Group H] [DecidableEq U] [MulSemiringAction H U]
    (K : Subfield L) (V : WeierstrassCurve L) (u v : U)
    (hp : Affine.Nonsingular (V.map (algebraMap L U)) u v)
    (f : U →ₐ[L] LaurentSeries L) (ou : (f u).order = -2)
    (kernel : H → V.toAffine.Point)
    (hn : ∀ a, a ≠ 1 → kernel a ≠ 0)
    (hk : ∀ a, a ≠ 1 → ∀ b, affineCoords V.toAffine (kernel a) b ∈ K)
    (ht : ∀ a : H, a ≠ 1 → ∀ b : Bool,
      affineCoords (V.map (algebraMap L U)).toAffine
        (Point.some u v hp + traceKernelPoint V U (kernel a)) b =
          a • (if b then v else u)) :
    ∀ a : H, a ≠ 1 → traceAffineShift K (V.map (algebraMap L U)) u v hp a := by
  intro a ha
  have hn' := hn a ha
  have hk' := hk a ha
  have ht' := ht a ha
  generalize kernel a = q at hn' hk' ht'
  cases q with
  | zero => exact (hn' rfl).elim
  | some i j hij =>
    have hq := (V.toAffine.map_nonsingular (algebraMap L U).injective i j).mpr hij
    obtain ⟨r,s,hr,he,_⟩ := chord_sum_affine hp hq (trace_ne_constant f ou i)
    simp only [traceKernelPoint, he] at ht'
    have er : r = a • u := ht' false
    have es : s = a • v := ht' true
    subst r
    subst s
    exact ⟨i,j,hk' false,hk' true,hq,hr,he⟩

end Q484.Crystal

