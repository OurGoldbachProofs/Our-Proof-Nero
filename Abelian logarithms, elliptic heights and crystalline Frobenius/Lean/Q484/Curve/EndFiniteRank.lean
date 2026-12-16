import Q484.Rank.PointBasis

namespace Q484.Curve
open Module Q484.Rank

variable (R : Type*) [AddCommGroup R] [Module.Finite ℤ R]

theorem endFiniteDimensional : FiniteDimensional ℚ (TensorProduct ℤ ℚ R) := by
  infer_instance

/-- Choose rational basis vectors lifted from R by clearing denominators.
Their lifts are integrally independent, even when R has torsion. -/
theorem endFiniteRank : finrank ℚ (TensorProduct ℤ ℚ R) ≤ finrank ℤ R := by
  let _ := endFiniteDimensional R
  obtain ⟨v,b,hb⟩ := exists_point_basis R ℚ
  have hv : LinearIndependent ℤ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have hh := congrArg (rationalTensor R) hc
    rw [map_sum, map_zero] at hh
    simp only [map_zsmul, hb] at hh
    have hq : ∑ j, (c j : ℚ) • b j = 0 := by
      simp only [Int.cast_smul_eq_zsmul]
      exact hh
    have hi := Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => (c j : ℚ)) hq i
    exact_mod_cast hi
  simpa using hv.fintype_card_le_finrank

end Q484.Curve
