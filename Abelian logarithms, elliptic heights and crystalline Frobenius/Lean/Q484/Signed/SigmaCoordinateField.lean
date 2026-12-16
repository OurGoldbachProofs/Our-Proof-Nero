import Q484.Signed.SigmaCoordinate

namespace Q484.Signed
open Polynomial WeierstrassCurve.Affine

variable {K : Type*} [Field K] (V : WeierstrassCurve.Affine K)

theorem sigma_function_field_gen :
    IntermediateField.adjoin K ({
      algebraMap V.CoordinateRing V.FunctionField (AdjoinRoot.of V.polynomial X),
      algebraMap V.CoordinateRing V.FunctionField (AdjoinRoot.root V.polynomial)} :
        Set V.FunctionField) = ⊤ := by
  let i := algebraMap V.CoordinateRing V.FunctionField
  let j := algebraMap K[X] V.CoordinateRing
  let L := IntermediateField.adjoin K ({i (j X), i (AdjoinRoot.root V.polynomial)} :
    Set V.FunctionField)
  have hx : i (j X) ∈ L := IntermediateField.subset_adjoin K _ (by simp)
  have hy : i (AdjoinRoot.root V.polynomial) ∈ L := IntermediateField.subset_adjoin K _ (by simp)
  have hc (b : K) : i (j (C b)) ∈ L := by
    have h := L.algebraMap_mem b
    rw [IsScalarTower.algebraMap_apply K V.CoordinateRing V.FunctionField,
      IsScalarTower.algebraMap_apply K K[X] V.CoordinateRing] at h
    exact h
  have hp (p : K[X]) : i (j p) ∈ L := by
    induction p using Polynomial.induction_on with
    | C b => exact hc b
    | add a b ha hb => rw [map_add, map_add]; exact L.add_mem ha hb
    | monomial n b _ =>
      rw [map_mul, map_pow, map_mul, map_pow]
      exact L.mul_mem (hc b) (L.pow_mem hx (n + 1 : ℕ))
  have ha (z : V.CoordinateRing) : i z ∈ L := by
    obtain ⟨a,b,rfl⟩ := CoordinateRing.exists_smul_basis_eq z
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, map_add, map_mul]
    exact L.add_mem (hp a) (L.mul_mem (hp b) hy)
  apply top_unique
  intro z _
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective V.CoordinateRing z
  exact L.div_mem (ha a) (ha b)

theorem sigma_function_field_fraction :
    IsFractionRing (Algebra.adjoin K ({
      algebraMap V.CoordinateRing V.FunctionField (AdjoinRoot.of V.polynomial X),
      algebraMap V.CoordinateRing V.FunctionField (AdjoinRoot.root V.polynomial)} :
        Set V.FunctionField)) V.FunctionField :=
  sigma_adjoin_fraction (sigma_function_field_gen V)

end Q484.Signed
