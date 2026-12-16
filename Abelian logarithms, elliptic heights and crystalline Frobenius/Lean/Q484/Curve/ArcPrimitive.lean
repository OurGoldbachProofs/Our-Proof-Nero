import Mathlib

namespace Q484.Curve
open Cardinal Polynomial

variable {F : Type} [Field F] [CharZero F]

theorem arc_primitive_field {K : Type} [Field K] [Algebra F K] [Algebra.EssFiniteType F K]
    (hk : Algebra.trdeg F K ≤ 1) (t : K) (ht : Transcendental F t) :
    let E := IntermediateField.adjoin F ({t} : Set K)
    FiniteDimensional E K ∧ ∃ b : K, IntermediateField.adjoin E ({b} : Set K) = ⊤ := by
  let E := IntermediateField.adjoin F ({t} : Set K)
  have hp : Algebra.trdeg F E ≠ 0 := by
    intro h
    let _ : Algebra.IsAlgebraic F E := trdeg_eq_zero_iff.mp h
    let u : E := ⟨t,IntermediateField.subset_adjoin F _ (Set.mem_singleton t)⟩
    exact ht ((Algebra.IsAlgebraic.isAlgebraic (R := F) u).algHom E.val)
  have hz : Algebra.trdeg E K = 0 := by
    by_contra hn
    rw [← trdeg_add_eq F E (A := K)] at hk
    have htwo : (1 : Cardinal.{0}) + 1 ≤ 1 :=
      (add_le_add (Cardinal.one_le_iff_ne_zero.mpr hp)
        (Cardinal.one_le_iff_ne_zero.mpr hn)).trans hk
    norm_num at htwo
  let _ : Algebra.IsAlgebraic E K := trdeg_eq_zero_iff.mp hz
  let _ : Algebra.EssFiniteType E K := .of_comp F E K
  let hfin : FiniteDimensional E K := by
    apply Algebra.finite_of_essFiniteType_of_isAlgebraic
  let _ : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  exact ⟨hfin, Field.exists_primitive_element E K⟩

theorem arc_primitive {R : Type} [CommRing R] [IsDomain R] [Algebra F R]
    [Algebra.FiniteType F R] (K : Type) [Field K] [Algebra F K] [Algebra R K]
    [IsFractionRing R K] [IsScalarTower F R K]
    (hk : Algebra.trdeg F K ≤ 1) (t : R) (ht : Transcendental F t) :
    let E := IntermediateField.adjoin F ({algebraMap R K t} : Set K)
    FiniteDimensional E K ∧ ∃ b : K, IntermediateField.adjoin E ({b} : Set K) = ⊤ := by
  let _ : Algebra.EssFiniteType R K := .of_isLocalization _ (nonZeroDivisors R)
  let _ : Algebra.EssFiniteType F K := .comp F R K
  let i := IsScalarTower.toAlgHom F R K
  have hi : Transcendental F (i t) := by
    rw [transcendental_iff_injective]
    intro p q h
    rw [aeval_algHom_apply,aeval_algHom_apply] at h
    exact (transcendental_iff_injective.mp ht) (IsFractionRing.injective R K h)
  exact arc_primitive_field hk (i t) hi

end Q484.Curve
