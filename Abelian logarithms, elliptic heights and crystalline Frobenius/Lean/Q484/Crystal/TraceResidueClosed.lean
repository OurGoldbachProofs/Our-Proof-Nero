import Mathlib

namespace Q484.Crystal
open Polynomial IsLocalRing

theorem trace_integrally_closed_residue (R : Type*) [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsIntegrallyClosed R] (L : Type*) [Field L] [Algebra R L]
    [IsFractionRing R L] [IsAlgClosed L] : IsAlgClosed (ResidueField R) := by
  apply IsAlgClosed.of_exists_root
  intro p hm hp
  have lift : p ∈ Polynomial.lifts (residue R) := by
    rw [lifts_iff_coeff_lifts]
    exact fun n => residue_surjective (p.coeff n)
  obtain ⟨q,hq,hd,hmon⟩ := lifts_and_degree_eq_and_monic lift hm
  have hdeg : (q.map (algebraMap R L)).degree ≠ 0 := by
    rw [degree_map_eq_of_injective (IsFractionRing.injective R L),hd]
    exact (degree_pos_of_irreducible hp).ne'
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ hdeg
  rw [IsRoot] at hx
  have hi : IsIntegral R x := by
    refine ⟨q,hmon,?_⟩
    rw [← eval_map]
    exact hx
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have he : q.eval y = 0 := by
    apply IsFractionRing.injective R L
    rw [map_zero, ← eval_map_apply,hy]
    exact hx
  exact ⟨residue R y, by rw [← hq, eval_map_apply,he,map_zero]⟩

theorem trace_residue_closed {L : Type*} [Field L] [IsAlgClosed L]
    (B : ValuationSubring L) : IsAlgClosed (ResidueField B) :=
  trace_integrally_closed_residue B L

theorem trace_residue_infinite {L : Type*} [Field L] [IsAlgClosed L]
    (B : ValuationSubring L) : Infinite (ResidueField B) := by
  have closed : IsAlgClosed (ResidueField B) := trace_residue_closed B
  infer_instance

end Q484.Crystal
