import Q484.Signed.CMCommon

namespace Q484.Crystal

def endoEntries {K α ι : Type} (M : α → ι → Matrix (Fin 2) (Fin 2) K)
    (x : α) : Set K :=
  Set.range fun q : ι × Fin 2 × Fin 2 => M x q.1 q.2.1 q.2.2

theorem endo_entries_mem (F : Type) {K α ι : Type} [Field F] [Field K] [Algebra F K]
    (M : α → ι → Matrix (Fin 2) (Fin 2) K) (x : α)
    (X : Matrix (Fin 2) (Fin 2) K) (j : ι) (A B : (Matrix (Fin 2) (Fin 2) F)ˣ)
    (h : (algebraMap F K).mapMatrix A.val * X = M x j * (algebraMap F K).mapMatrix B.val)
    (i k : Fin 2) : X i k ∈ IntermediateField.adjoin F (endoEntries M x) := by
  have hX : X i k ∈ IntermediateField.adjoin F
      (Set.range fun p : Fin 2 × Fin 2 => X p.1 p.2) :=
    IntermediateField.subset_adjoin F _ ⟨(i,k), rfl⟩
  rw [Q484.Signed.cmCommon A B X (M x j) h] at hX
  have hle : IntermediateField.adjoin F
      (Set.range fun p : Fin 2 × Fin 2 => M x j p.1 p.2) ≤
      IntermediateField.adjoin F (endoEntries M x) := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨p, rfl⟩
    exact IntermediateField.subset_adjoin F _ ⟨(j,p), rfl⟩
  exact hle hX

end Q484.Crystal
