import Q484.Crystal.TraceCommonFormula
import Q484.Crystal.AvoidVertical

namespace Q484.Crystal
open Filter MvPolynomial

/-- One principal affine neighbourhood on the source suffices for the common formula. -/
theorem trace_formula_open {B L : Type*} [CommRing B] [Field L]
    (i : B →+* L) (E V : WeierstrassCurve L)
    (q : E.toAffine.Point → V.toAffine.Point)
    (P Q : Bool → MvPolynomial Bool B) (D : MvPolynomial Bool B)
    (x : E.toAffine.Point) (hx : x ≠ 0) (hd : eval₂ i (affineCoords E.toAffine x) D ≠ 0)
    (eq : ∀ y, y ≠ 0 → eval₂ i (affineCoords E.toAffine y) D ≠ 0 →
      q y ≠ 0 ∧ ∀ b, eval₂ i (affineCoords E.toAffine y) (Q b) ≠ 0 ∧
        affineCoords V.toAffine (q y) b =
          eval₂ i (affineCoords E.toAffine y) (P b) / eval₂ i (affineCoords E.toAffine y) (Q b)) :
    TraceCommonFormula i E V q P Q := by
  have he : eval (affineCoords E.toAffine x) (map i D) ≠ 0 := by rw [eval_map]; exact hd
  filter_upwards [affine_polynomial_cofinite E.toAffine _ x hx he] with y hy
  refine ⟨hy.1,eq y hy.1 ?_⟩
  have h := hy.2
  rw [eval_map] at h
  exact h

end Q484.Crystal


