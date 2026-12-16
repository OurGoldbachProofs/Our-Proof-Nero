import Q484.CrystalFull.ResidueCut

namespace Q484.CrystalFull
open IsLocalRing Polynomial

/-- Reducing a primitive integer polynomial leaves at least one nonzero
coefficient, regardless of the ramification at the chosen place. -/
theorem residue_algebraic_over_field {K : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (V : ValuationSubring K) (F : Type*) [Field F]
    [Algebra F (ResidueField V)] : Algebra.IsAlgebraic F (ResidueField V) := by
  constructor
  intro y
  obtain ⟨x,rfl⟩ := residue_surjective y
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have alg : IsAlgebraic ℤ (x : K) :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x : K)).restrictScalars ℤ
  obtain ⟨f,hf,he⟩ := alg
  have van : aeval x f.primPart = 0 := by
    apply (show Function.Injective V.toSubring.subtype from Subtype.val_injective)
    have eq : (algebraMap ℤ K).comp (RingHom.id ℤ) =
        V.toSubring.subtype.comp (algebraMap ℤ V) := by ext; simp
    rw [map_aeval_eq_aeval_map eq,Polynomial.map_id,map_zero]
    exact aeval_primPart_eq_zero hf he
  refine ⟨f.primPart.map (algebraMap ℤ F),?_,?_⟩
  · obtain ⟨m,_,hm,_⟩ := primitive_residue_index V f.primPart f.isPrimitive_primPart
    intro hz
    have h := congrArg (fun q : F[X] => q.coeff m) hz
    simp only [coeff_map,coeff_zero,algebraMap_int_eq] at h
    apply hm
    simpa using congrArg (algebraMap F (ResidueField V)) h
  · have eq : (algebraMap F (ResidueField V)).comp (algebraMap ℤ F) =
        (residue V).comp (algebraMap ℤ V) := by ext; simp
    rw [← map_aeval_eq_aeval_map eq,van,map_zero]

end Q484.CrystalFull

