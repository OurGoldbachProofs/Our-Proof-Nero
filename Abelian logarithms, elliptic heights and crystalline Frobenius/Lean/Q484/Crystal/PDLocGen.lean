import Q484.Crystal.PDGen

namespace Q484.Crystal
open WeierstrassCurve.Affine Polynomial KaehlerDifferential
noncomputable section
variable {R : Type*} [CommRing R] (V : WeierstrassCurve.Affine R)
    (A : Type*) [CommRing A] [Algebra R A] [Algebra V.CoordinateRing A]
    [IsScalarTower R V.CoordinateRing A]

abbrev pdLocX := algebraMap V.CoordinateRing A (AdjoinRoot.of V.polynomial X)
abbrev pdLocY := algebraMap V.CoordinateRing A (AdjoinRoot.root V.polynomial)

theorem pdLocGen (M : Submonoid V.CoordinateRing) [IsLocalization M A] :
    ∀ z : A, ∃ t ∈ Algebra.adjoin R ({pdLocX V A,pdLocY V A} : Set A),
      IsUnit t ∧ z*t ∈ Algebra.adjoin R ({pdLocX V A,pdLocY V A} : Set A) := by
  let i := IsScalarTower.toAlgHom R V.CoordinateRing A
  let u := i (AdjoinRoot.of V.polynomial X)
  let v := i (AdjoinRoot.root V.polynomial)
  let S := Algebra.adjoin R ({u,v} : Set A)
  have eq : i.comp (AdjoinRoot.ofAlgHom R V.polynomial) = aeval u :=
    Polynomial.algHom_ext (aeval_X u).symm
  have mem (p : R[X]) : i (algebraMap R[X] V.CoordinateRing p) ∈ S := by
    change (i.comp (AdjoinRoot.ofAlgHom R V.polynomial)) p ∈ S
    rw [eq]
    exact Algebra.adjoin_mono (show ({u} : Set A) ⊆ {u,v} by simp)
      (aeval_mem_adjoin_singleton R u)
  have image (a : V.CoordinateRing) : i a ∈ S := by
    obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq a
    change i (p • (1 : V.CoordinateRing) + q • AdjoinRoot.root V.polynomial) ∈ S
    rw [Algebra.smul_def, Algebra.smul_def, map_add, map_mul, map_mul, map_one, mul_one]
    exact S.add_mem (mem p) (S.mul_mem (mem q)
      (show v ∈ S from Algebra.subset_adjoin (by simp)))
  intro z
  obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj M z
  refine ⟨algebraMap V.CoordinateRing A b.val,image b.val,IsLocalization.map_units A b,?_⟩
  change z * algebraMap V.CoordinateRing A b.val = algebraMap V.CoordinateRing A a at h
  rw [h]
  exact image a

theorem pdLocGen_x (M : Submonoid V.CoordinateRing) [IsLocalization M A]
    (h : (V.map (algebraMap R A)).Equation (pdLocX V A) (pdLocY V A))
    (hy : IsUnit (2*pdLocY V A + algebraMap R A V.a₁*pdLocX V A + algebraMap R A V.a₃)) :
    ∀ w : (KaehlerDifferential R A), ∃ c : A, c • D R A (pdLocX V A) = w :=
  pdGen_x V h (pdLocGen V A M) hy

theorem pdLocGen_y (M : Submonoid V.CoordinateRing) [IsLocalization M A]
    (h : (V.map (algebraMap R A)).Equation (pdLocX V A) (pdLocY V A))
    (hx : IsUnit (algebraMap R A V.a₁*pdLocY V A -
      (3*(pdLocX V A)^2 + 2*algebraMap R A V.a₂*pdLocX V A + algebraMap R A V.a₄))) :
    ∀ w : (KaehlerDifferential R A), ∃ c : A, c • D R A (pdLocY V A) = w :=
  pdGen_y V h (pdLocGen V A M) hx

end
end Q484.Crystal

