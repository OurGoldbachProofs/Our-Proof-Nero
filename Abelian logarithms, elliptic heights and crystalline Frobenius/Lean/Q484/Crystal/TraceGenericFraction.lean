import Mathlib

namespace Q484.Crystal
open WeierstrassCurve.Affine Polynomial

theorem trace_generic_fraction {L : Type*} [Field L] (V : WeierstrassCurve.Affine L) :
    IsFractionRing (Algebra.adjoin L
      ({algebraMap V.CoordinateRing V.FunctionField (AdjoinRoot.of V.polynomial X),
        algebraMap V.CoordinateRing V.FunctionField (AdjoinRoot.root V.polynomial)} :
        Set V.FunctionField)) V.FunctionField := by
  let i := IsScalarTower.toAlgHom L V.CoordinateRing V.FunctionField
  let u := i (AdjoinRoot.of V.polynomial X)
  let v := i (AdjoinRoot.root V.polynomial)
  let R := Algebra.adjoin L ({u,v} : Set V.FunctionField)
  have eq : i.comp (AdjoinRoot.ofAlgHom L V.polynomial) = aeval u :=
    Polynomial.algHom_ext (aeval_X u).symm
  have mem (p : L[X]) : i (algebraMap L[X] V.CoordinateRing p) ∈ R := by
    change (i.comp (AdjoinRoot.ofAlgHom L V.polynomial)) p ∈ R
    rw [eq]
    exact Algebra.adjoin_mono (show ({u} : Set V.FunctionField) ⊆ {u,v} by simp)
      (aeval_mem_adjoin_singleton L u)
  have image (a : V.CoordinateRing) : i a ∈ R := by
    obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq a
    change i (p • (1 : V.CoordinateRing) + q • AdjoinRoot.root V.polynomial) ∈ R
    rw [Algebra.smul_def, Algebra.smul_def, map_add, map_mul, map_mul, map_one, mul_one]
    exact R.add_mem (mem p) (R.mul_mem (mem q)
      (show v ∈ R from Algebra.subset_adjoin (by simp)))
  letI : FaithfulSMul R V.FunctionField :=
    (faithfulSMul_iff_algebraMap_injective R V.FunctionField).mpr Subtype.val_injective
  refine IsFractionRing.of_field R V.FunctionField fun z ↦ ?_
  obtain ⟨a,b,_,he⟩ := IsFractionRing.div_surjective V.CoordinateRing z
  exact ⟨⟨i a,image a⟩, ⟨i b,image b⟩, he.symm⟩

end Q484.Crystal
