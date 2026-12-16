import Q484.Curve.IndependentDerivation
import Q484.Curve.ClearDerivations

namespace Q484.Curve
variable {F R : Type*} [Field F] [CharZero F] [CommRing R] [IsDomain R] [Algebra F R]
    [Algebra.FiniteType F R] {g : ℕ}

set_option maxHeartbeats 1500000 in
theorem independent_frame (t : Fin g → R) (ht : AlgebraicIndependent F t) :
    ∃ s : R, s ≠ 0 ∧ ∃ D : Fin g → Derivation F R R,
      ∀ i j, D i (t j) = if i = j then s else 0 := by
  let K := FractionRing R
  letI : Algebra.EssFiniteType R K := .of_isLocalization _ (nonZeroDivisors R)
  letI : Algebra.EssFiniteType F K := .comp F R K
  let a := IsScalarTower.toAlgHom F R K
  have hu : AlgebraicIndependent F (a ∘ t) := by
    rw [algebraicIndependent_iff_injective_aeval]
    have he : MvPolynomial.aeval (a ∘ t) = a.comp (MvPolynomial.aeval t) := by
      ext i
      simp
    rw [he]
    exact (IsFractionRing.injective R K).comp (algebraicIndependent_iff_injective_aeval.mp ht)
  choose δ hδ using fun i : Fin g => independent_derivation hu (fun j => if i = j then 1 else 0)
  obtain ⟨s,hs,D,hD⟩ := clearDerivations R δ
  refine ⟨s,hs,D,?_⟩
  intro i j
  apply IsFractionRing.injective R K
  rw [hD]
  change algebraMap R K s * δ i ((a ∘ t) j) = _
  rw [hδ]
  split <;> simp

end Q484.Curve
