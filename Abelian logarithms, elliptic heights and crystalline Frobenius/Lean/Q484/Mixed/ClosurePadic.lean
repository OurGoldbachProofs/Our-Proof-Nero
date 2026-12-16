import Q484.Mixed.ClosureField

namespace Q484.Mixed

variable (p : ℕ) [Fact p.Prime] {L : Type*} [NontriviallyNormedField L]
    [NormedAlgebra ℚ_[p] L] (C : Subfield L) (hc : IsClosed (C : Set L))

include hc in
theorem closedSubfield_padic_mem (a : ℚ_[p]) : algebraMap ℚ_[p] L a ∈ C := by
  refine DenseRange.induction_on (Padic.denseRange_ratCast p) a
    (hc.preimage (continuous_algebraMap ℚ_[p] L)) ?_
  intro q
  rw [map_ratCast]
  exact SubfieldClass.ratCast_mem C q

/-- The ambient p-adic embedding with codomain restricted to the closed subfield. -/
noncomputable def closedSubfieldPadicMap : ℚ_[p] →+* C where
  toFun a := ⟨algebraMap ℚ_[p] L a, closedSubfield_padic_mem p C hc a⟩
  map_zero' := Subtype.ext (map_zero (algebraMap ℚ_[p] L))
  map_one' := Subtype.ext (map_one (algebraMap ℚ_[p] L))
  map_add' a b := Subtype.ext (map_add (algebraMap ℚ_[p] L) a b)
  map_mul' a b := Subtype.ext (map_mul (algebraMap ℚ_[p] L) a b)

@[instance_reducible] noncomputable def closedSubfieldPadicAlgebra :
    NormedAlgebra ℚ_[p] C := by
  letI := (closedSubfieldPadicMap p C hc).toAlgebra
  refine { norm_smul_le := ?_ }
  intro a x
  change ‖algebraMap ℚ_[p] L a * (x : L)‖ ≤ ‖a‖ * ‖(x : L)‖
  rw [norm_mul, norm_algebraMap']

theorem closedSubfieldPadic_coe (a : ℚ_[p]) :
    letI := closedSubfieldPadicAlgebra p C hc
    ((algebraMap ℚ_[p] C a : C) : L) = algebraMap ℚ_[p] L a := by
  rfl

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [Algebra K L]
    (σ : F →ₐ[K] L)

theorem closureField_padic_mem (a : ℚ_[p]) : algebraMap ℚ_[p] L a ∈ closureField σ :=
  closedSubfield_padic_mem p (closureField σ).toSubfield
    (show IsClosed (closure (Set.range σ)) from isClosed_closure) a

@[instance_reducible] noncomputable def closureFieldPadicAlgebra :
    NormedAlgebra ℚ_[p] (closureField σ) :=
  closedSubfieldPadicAlgebra p (closureField σ).toSubfield
    (show IsClosed (closure (Set.range σ)) from isClosed_closure)

theorem closureFieldPadic_coe (a : ℚ_[p]) :
    letI := closureFieldPadicAlgebra p σ
    ((algebraMap ℚ_[p] (closureField σ) a : closureField σ) : L) =
      algebraMap ℚ_[p] L a := by
  rfl

include p in
theorem closureField_ultrametric : IsUltrametricDist (closureField σ) := by
  letI := closureFieldPadicAlgebra p σ
  exact IsUltrametricDist.of_normedAlgebra ℚ_[p]

end Q484.Mixed
