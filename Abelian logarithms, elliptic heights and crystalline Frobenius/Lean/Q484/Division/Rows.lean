import Q484.Division.Descent
import Q484.Division.Stabilizer
import Q484.Readout.SchemeGrid

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Division
open Q484.Geometry Q484.Readout

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  {E : Over (Spec (.of K))} [GrpObj E] [IsCommMonObj E]

/-- The field of the marked division scheme and the cyclotomic points. -/
noncomputable abbrev levelField (N : ℕ) (Q : fieldRows E Ω) :=
  IntermediateField.fixedField (divStabilizer K Ω N Q)

theorem roots_in_level (N : ℕ) (Q : fieldRows E Ω) (z : Ω) (hz : z ^ N = 1) :
    z ∈ levelField N Q := by
  exact (IntermediateField.mem_fixedField_iff _ z).mpr
    fun σ hσ => (mem_divStabilizer.mp hσ).2.2 z hz

/-- Every row, including the unmarked torsion row j = 0, is defined over the same field. -/
theorem row_descends (N : ℕ) (Q : fieldRows E Ω) (j : ℕ)
    (Y : fieldRows E Ω) (hY : N • Y = j • (N • Q)) :
    ∃ y, towerPoints K (levelField N Q) Ω E y = Y := by
  apply descendFixed E (divStabilizer K Ω N Q) Y
  intro σ hσ
  have ht : N • (Y - j • Q) = 0 := by
    rw [smul_sub, hY, smul_comm N j Q, sub_self]
  have he := (mem_divStabilizer.mp hσ).1 _ ht
  rw [smul_sub, smul_comm σ j Q, (mem_divStabilizer.mp hσ).2.1] at he
  exact sub_left_inj.mp he

theorem torsion_descends_to_level (N : ℕ) (Q : fieldRows E Ω)
    (Y : fieldRows E Ω) (hY : N • Y = 0) :
    ∃ y, towerPoints K (levelField N Q) Ω E y = Y :=
  row_descends N Q 0 Y (by rw [zero_smul, hY])

theorem division_descends_to_level (N : ℕ) (Q : fieldRows E Ω) :
    ∃ y, towerPoints K (levelField N Q) Ω E y = Q :=
  row_descends N Q 1 Q (by rw [one_smul])

end Q484.Division
