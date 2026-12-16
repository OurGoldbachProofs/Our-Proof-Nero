import Mathlib

namespace Q484.Crystal
open WeierstrassCurve.Affine Polynomial

/-- The generic affine coordinates determine a map out of the function field. -/
theorem trace_generic_ext {L U : Type*} [Field L] [Field U] [Algebra L U]
    (V : WeierstrassCurve.Affine L) (f g : V.FunctionField →ₐ[L] U)
    (hx : f (algebraMap V.CoordinateRing V.FunctionField (AdjoinRoot.of V.polynomial X)) =
      g (algebraMap V.CoordinateRing V.FunctionField (AdjoinRoot.of V.polynomial X)))
    (hy : f (algebraMap V.CoordinateRing V.FunctionField (AdjoinRoot.root V.polynomial)) =
      g (algebraMap V.CoordinateRing V.FunctionField (AdjoinRoot.root V.polynomial))) :
    f = g := by
  let i := IsScalarTower.toAlgHom L V.CoordinateRing V.FunctionField
  have he : f.comp i = g.comp i :=
    AdjoinRoot.algHom_ext' (Polynomial.algHom_ext hx) hy
  have h (a : V.CoordinateRing) :
      f (algebraMap V.CoordinateRing V.FunctionField a) =
      g (algebraMap V.CoordinateRing V.FunctionField a) :=
    DFunLike.congr_fun he a
  apply AlgHom.ext
  intro z
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective V.CoordinateRing z
  rw [map_div₀, map_div₀, h a, h b]

end Q484.Crystal
