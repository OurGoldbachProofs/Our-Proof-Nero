import Mathlib

namespace Q473Plus.Cad

open LieAlgebra Set

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

theorem finite_ideals [IsSemisimple k L] [Module.Finite k L] :
    (Set.univ : Set (LieIdeal k L)).Finite := by
  have hs : {I : LieIdeal k L | IsAtom I}.Finite :=
    WellFoundedGT.finite_of_sSupIndep IsSemisimple.sSupIndep_isAtom
  refine (hs.powerset.image (fun S => sSup S)).subset ?_
  intro I _
  obtain ⟨S, hS, he⟩ := (IsSemisimple.booleanGenerators k L).atomistic I
    (by rw [IsSemisimple.sSup_atoms_eq_top]; exact le_top)
  exact ⟨S, hS, he.symm⟩

def visibleFactors (D : LieIdeal k L) :=
  {I : LieIdeal k L // IsAtom I ∧ ¬ I ≤ D}

def retainedSum (D : LieIdeal k L) : LieIdeal k L :=
  ⨆ i : visibleFactors D, i.val

theorem retained_sup [IsSemisimple k L] (D : LieIdeal k L) :
    retainedSum D ⊔ D = ⊤ := by
  apply top_unique
  rw [← IsSemisimple.sSup_atoms_eq_top (R := k) (L := L)]
  apply sSup_le
  intro I hI
  by_cases h : I ≤ D
  · exact h.trans le_sup_right
  · exact (le_iSup (fun i : visibleFactors D => i.val) ⟨I, hI, h⟩).trans le_sup_left

theorem retained_ne_bot [IsSemisimple k L] (D : LieIdeal k L) (hd : D ≠ ⊤) :
    retainedSum D ≠ ⊥ := by
  intro h
  exact hd (by simpa [h] using retained_sup D)

theorem retained_witness (D : LieIdeal k L) (i : visibleFactors D) :
    ∃ x ∈ i.val, x ∉ D := by
  by_contra! h
  exact i.property.2 fun _ hx => h _ hx

end Q473Plus.Cad
