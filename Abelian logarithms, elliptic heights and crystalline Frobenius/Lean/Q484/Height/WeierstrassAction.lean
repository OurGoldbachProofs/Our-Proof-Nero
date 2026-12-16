import Mathlib

namespace Q484.Height
open WeierstrassCurve.Affine
noncomputable section

variable {K : Type*} [Field K] (E : WeierstrassCurve.Affine K)
  (L : Type*) [Field L] [Algebra K L] [DecidableEq L]

/-- The Galois action on the nonsingular point group, kept local to the chosen base. -/
def weierstrassAction :
    DistribMulAction (L ≃ₐ[K] L) (Point (E.baseChange L)) where
  smul g := Point.map (W' := E) g.toAlgHom
  one_smul := by intro P; cases P <;> rfl
  mul_smul := by intro g h P; cases P <;> rfl
  smul_zero g := map_zero (Point.map (W' := E) g.toAlgHom)
  smul_add g := map_add (Point.map (W' := E) g.toAlgHom)

variable [DecidableEq K]

def weierstrassBasePoint : E.Point →+ Point (E.baseChange L) :=
  Point.baseChange (W' := E) K L

theorem weierstrassBasePoint_fixed (P : E.Point) (g : L ≃ₐ[K] L) :
    letI := weierstrassAction E L
    g • weierstrassBasePoint E L P = weierstrassBasePoint E L P :=
  Point.map_baseChange (W' := E) g.toAlgHom P

end
end Q484.Height
