import Q484.Division.ReceivingSplit
import Q484.Division.Rows

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Division
open Q484.Geometry Q484.Readout
variable {K D L Ω : Type} [Field K] [Field D] [Field L] [Field Ω]
    [Algebra K D] [Algebra K L] [Algebra K Ω]
    {A : AbelianVariety K} (E : VectorExtension A)
    {I : Type} {N : ℕ}

theorem receiving_avail (F : IntermediateField K Ω) (q : E.ambientPoints Ω)
    (hF : F = levelField N q) :
    ∀ b : E.ambientPoints Ω, N • b = 0 →
      ∃ a : E.ambientPoints F, towerPoints K F Ω E.total a = b := by
  subst F
  exact torsion_descends_to_level N q

/-- Subtracting the analytic part effects a translation of the finite label
at each j, hence preserves all single-row counts. -/
theorem receiving_label_shift (label : (I → ZMod N) →+ E.ambientPoints D)
    (σ : D →ₐ[K] L) (Q : E.ambientPoints D) (z : E.ambientPoints L)
    (v : I → ZMod N) (hv : receivingPoints E σ (label v) = receivingPoints E σ Q - z)
    (j : ℕ) (a : I → ZMod N) :
    receivingPoints E σ (j • Q + label a) =
      receivingPoints E σ (label (a + j • v)) + j • z := by
  simp only [map_add, map_nsmul, hv, smul_sub]
  abel

end Q484.Division
