import Mathlib

namespace Q484.Signed

variable {ι F L : Type*} [Fintype ι] [DecidableEq ι] [Field F] [Field L] [Algebra F L]

private theorem cmEntryContainment (A B : Matrix ι ι F) (X Y : Matrix ι ι L)
    (h : X = (algebraMap F L).mapMatrix A * Y * (algebraMap F L).mapMatrix B) :
    IntermediateField.adjoin F (Set.range fun ij : ι × ι => X ij.1 ij.2) ≤
      IntermediateField.adjoin F (Set.range fun ij : ι × ι => Y ij.1 ij.2) := by
  let E := IntermediateField.adjoin F (Set.range fun ij : ι × ι => Y ij.1 ij.2)
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨⟨i,j⟩, rfl⟩
  change X i j ∈ E
  rw [h, Matrix.mul_apply]
  apply E.sum_mem
  intro k _
  apply E.mul_mem _ (E.algebraMap_mem (B k j))
  rw [Matrix.mul_apply]
  apply E.sum_mem
  intro m _
  apply E.mul_mem (E.algebraMap_mem (A i m))
  exact IntermediateField.subset_adjoin F _ ⟨(m,k), rfl⟩

/-- Lines 3876–3888. The two algebraic pullbacks may be different.
    The Frobenius naturality identity identifies the generated fields. -/
theorem cmCommon (A B : (Matrix ι ι F)ˣ) (X Y : Matrix ι ι L)
    (h : (algebraMap F L).mapMatrix A.val * X = Y * (algebraMap F L).mapMatrix B.val) :
    IntermediateField.adjoin F (Set.range fun ij : ι × ι => X ij.1 ij.2) =
      IntermediateField.adjoin F (Set.range fun ij : ι × ι => Y ij.1 ij.2) := by
  apply le_antisymm
  · apply cmEntryContainment A.inv B.val
    rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, ← map_mul, A.inv_val, map_one,
      Matrix.one_mul]
  · apply cmEntryContainment A.val B.inv
    rw [h, Matrix.mul_assoc, ← map_mul, B.val_inv, map_one, Matrix.mul_one]

end Q484.Signed
