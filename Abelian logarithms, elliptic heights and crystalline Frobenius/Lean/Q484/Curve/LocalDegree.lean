import Q484.Curve.LocalCompletion

namespace Q484.Curve
open Polynomial Module
open scoped TensorProduct Valued

theorem descentQuinticPadic : Irreducible (descentQuintic ℚ_[2]) := by
  have hi : Irreducible (descentQuintic ℤ_[2]) := by
    apply Monic.irreducible_of_irreducible_map PadicInt.toZMod _ (descentQuinticMonic ℤ_[2])
    simpa [descentQuintic] using descentQuinticModTwo
  have h : Irreducible ((descentQuintic ℤ_[2]).map (algebraMap ℤ_[2] ℚ_[2])) :=
    (Monic.irreducible_iff_irreducible_map_fraction_map (descentQuinticMonic ℤ_[2])).mp hi
  simpa [descentQuintic] using h

/-- The dense image of the global field lies in the closed image of
its scalar extension. The opposite bound follows by reduction modulo 2. -/
theorem descentLocalDegree [Algebra ℚ_[2] DescentCompletion]
    [ContinuousSMul ℚ_[2] DescentCompletion] :
    finrank ℚ_[2] DescentCompletion = 5 := by
  let Φ : ℚ_[2] ⊗[ℚ] DescentField →ₗ[ℚ_[2]] DescentCompletion :=
    (Algebra.TensorProduct.lift (Algebra.algHom ℚ_[2] ℚ_[2] DescentCompletion)
      (Algebra.algHom ℚ DescentField DescentCompletion) (fun _ _ => mul_comm ..)).toLinearMap
  have hd : DenseRange Φ := by
    apply (descentTwoPlace.denseRange_algebraMap DescentField).mono
    rintro _ ⟨l, rfl⟩
    exact ⟨1 ⊗ₜ l, by simp [Φ, Algebra.algHom]⟩
  have hs : Function.Surjective Φ := by
    rw [← Set.range_eq_univ, ← Φ.coe_range, ← Φ.range.isClosed_of_finiteDimensional.closure_eq]
    exact hd.closure_range
  have : Module.Finite ℚ_[2] DescentCompletion := .of_surjective Φ hs
  have upper := LinearMap.finrank_le_finrank_of_surjective hs
  rw [Module.finrank_baseChange, descentFieldDegree] at upper
  let x := algebraMap DescentField DescentCompletion descentTheta
  have hx : x ^ 5 = x ^ 3 + 1 := by
    simpa only [x, map_pow, map_add, map_one] using
      congrArg (algebraMap DescentField DescentCompletion) descentThetaRelation
  have hm : descentQuintic ℚ_[2] = minpoly ℚ_[2] x := by
    apply minpoly.eq_of_irreducible_of_monic descentQuinticPadic _ (descentQuinticMonic _)
    simp [descentQuintic, hx]
  have lower := minpoly.natDegree_le (A := ℚ_[2]) x
  rw [← hm, descentQuinticDegree] at lower
  exact le_antisymm upper lower

end Q484.Curve
