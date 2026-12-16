import Q484.Division.Stabilizer
import Q484.Division.Open
import Q484.Division.Code
import Q484.Division.Faithful
import Q484.Division.Fixed

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Division
open Q484.Geometry Q484.Readout

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  [CharZero K] [CharZero Ω] [IsAlgClosed Ω] [IsGalois K Ω]
  {E : Over (Spec (.of K))} [GrpObj E] [IsCommMonObj E]
  [LocallyOfFiniteType E.hom] {Idx : Type} [Fintype Idx] {N : ℕ} [NeZero N]

theorem level_finite_normal (Q : fieldRows E Ω)
    (fixed : ∀ σ : Ω ≃ₐ[K] Ω, σ • (N • Q) = N • Q)
    (label : (Idx → ZMod N) →+ fieldRows E Ω)
    (onto : ∀ x, N • x = 0 → ∃ v, label v = x)
    (tors : ∀ v, N • label v = 0) :
    let L := IntermediateField.fixedField (divStabilizer K Ω N Q)
    FiniteDimensional K L ∧ Normal K L ∧ L.fixingSubgroup = divStabilizer K Ω N Q ∧
    Module.finrank K L ≤ N ^ (Fintype.card Idx ^ 2 + Fintype.card Idx + 1) := by
  classical
  obtain ⟨ζ, hz⟩ := division_primitive_root Ω N
  let family : Option (Idx → ZMod N) → fieldRows E Ω := fun v => v.elim Q label
  obtain ⟨D, hD, hd⟩ := exists_finite_fixing_points E family ζ
  letI := hD
  letI := divStabilizer_normal fixed
  have hsub : D.fixingSubgroup ≤ divStabilizer K Ω N Q := by
    intro σ hσ
    obtain ⟨ha, hb⟩ := hd σ hσ
    refine mem_divStabilizer.mpr ⟨?_, ha none, division_fix_roots hz σ hb⟩
    intro x hx
    obtain ⟨v, rfl⟩ := onto x hx
    exact ha (some v)
  obtain ⟨hf, hn, he⟩ := fixedField_of_contains _ D hsub
  letI := hf
  letI := hn
  refine ⟨hf, hn, he, ?_⟩
  have bound := finrank_le_card_of_fixedField_encoder
    (IntermediateField.fixedField (divStabilizer K Ω N Q))
    (divStabilizer K Ω N Q) le_rfl (divisionCode label onto tors Q fixed hz)
    (fun σ τ h => by
      obtain ⟨ht, hq, hr⟩ := divisionCode_eq_fixed label onto tors Q fixed hz h
      exact mem_divStabilizer.mpr ⟨ht, hq, division_fix_roots hz _ hr⟩)
  rw [Nat.card_eq_fintype_card, codeSpace_card] at bound
  exact bound

end Q484.Division


