import Q484.Curve.ResidueOrder

namespace Q484.Curve

private theorem quinticBasis : ∃ b : Module.Basis (Fin 5) ℚ DescentField,
    ∀ i, b i = descentTheta ^ i.val := by
  let p := AdjoinRoot.powerBasis (descentQuinticMonic ℚ).ne_zero
  have d : p.dim = 5 := (AdjoinRoot.powerBasis_dim _).trans (descentQuinticDegree ℚ)
  refine ⟨p.basis.reindex (finCongr d), fun i => ?_⟩
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

private theorem powerDiag (n : ℕ) (v : ℤ) (h : n = 1 ∧ v = 0 ∨ n = 2 ∧ v = 2 ∨
    n = 3 ∧ v = 0 ∨ n = 4 ∧ v = 2) :
    Algebra.trace ℤ DescentIntegers (integralTheta ^ n) = v := by
  obtain ⟨b,hb⟩ := quinticBasis
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_trace_int]
  have castPow : ((integralTheta ^ n : DescentIntegers) : DescentField) = descentTheta ^ n :=
    map_pow (algebraMap DescentIntegers DescentField) integralTheta n
  rw [castPow]
  change Algebra.trace ℚ DescentField (descentTheta ^ n) = _
  rw [Algebra.trace_eq_matrix_trace b, Matrix.trace, Fin.sum_univ_five]
  simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, hb, ← pow_add]
  have h5 : descentTheta ^ 5 = b 3 + b 0 := by
    rw [hb, hb, descentThetaRelation]; simp
  have h6 : descentTheta ^ 6 = b 4 + b 1 := by
    rw [pow_succ, h5, hb, hb, hb, hb]; norm_num; ring
  have h7 : descentTheta ^ 7 = b 3 + b 0 + b 2 := by
    rw [pow_succ, h6, add_mul, hb 4, hb 1, hb 2]
    change descentTheta ^ 4 * descentTheta + descentTheta ^ 1 * descentTheta =
      b 3 + b 0 + descentTheta ^ 2
    rw [← pow_succ, h5, ← pow_succ]
  have h8 : descentTheta ^ 8 = b 4 + b 1 + b 3 := by
    rw [pow_succ, h7]; simp only [hb]; norm_num; ring
  have h1 : descentTheta ^ 1 = b 1 := (hb 1).symm
  have h2 : descentTheta ^ 2 = b 2 := (hb 2).symm
  have h3 : descentTheta ^ 3 = b 3 := (hb 3).symm
  have h4 : descentTheta ^ 4 = b 4 := (hb 4).symm
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    norm_num only [Fin.val_zero, Fin.val_one, show (2 : Fin 5).val = 2 by rfl, show (3 : Fin 5).val = 3 by rfl, show (4 : Fin 5).val = 4 by rfl, Nat.reduceAdd] <;>
    simp only [h1,h2,h3,h4,h5,h6,h7,h8,map_add,Module.Basis.repr_self,
      Finsupp.add_apply,Finsupp.single_apply] <;> norm_num [h3,h4,h5,h6,h7,h8,Module.Basis.repr_self,Finsupp.single_apply]

theorem powerTraceOne : Algebra.trace ℤ DescentIntegers (integralTheta ^ 1) = 0 :=
  powerDiag _ _ (by decide)

theorem powerTraceTwo : Algebra.trace ℤ DescentIntegers (integralTheta ^ 2) = 2 :=
  powerDiag _ _ (by decide)

theorem powerTraceThree : Algebra.trace ℤ DescentIntegers (integralTheta ^ 3) = 0 :=
  powerDiag _ _ (by decide)

theorem powerTraceFour : Algebra.trace ℤ DescentIntegers (integralTheta ^ 4) = 2 :=
  powerDiag _ _ (by decide)

end Q484.Curve


