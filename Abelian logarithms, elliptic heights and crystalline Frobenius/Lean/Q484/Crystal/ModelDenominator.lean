import Mathlib

namespace Q484.Crystal

open scoped nonZeroDivisors
open Polynomial

/-- A finite family in an algebraic extension of the fraction field has a
common denominator in the normalization, even for an infinite extension. -/
theorem model_denominator (A K : Type*) {L ι : Type*} [CommRing A] [IsDomain A]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
    [Algebra A L] [Algebra K L] [IsScalarTower A K L] [Algebra.IsAlgebraic K L]
    (s : Finset ι) (x : ι → L) :
    ∃ b : integralClosure A L, b ≠ 0 ∧ ∀ i ∈ s, (b : L) * x i ∈ integralClosure A L := by
  have ha : Algebra.IsAlgebraic A L := IsFractionRing.comap_isAlgebraic_iff.mpr
    (inferInstance : Algebra.IsAlgebraic K L)
  have hfr : IsFractionRing (integralClosure A L) L :=
    integralClosure.isFractionRing_of_algebraic (fun a h =>
      IsFractionRing.to_map_eq_zero_iff.mp
        ((map_eq_zero (algebraMap K L)).mp
          ((IsScalarTower.algebraMap_apply A K L a).symm.trans h)))
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (integralClosure A L)⁰ s x
  refine ⟨b.val, nonZeroDivisors.ne_zero b.property, ?_⟩
  intro i hi
  obtain ⟨c, hc⟩ := hb i hi
  rw [Algebra.smul_def] at hc
  change (c : L) = (b.val : L) * x i at hc
  rw [← hc]
  exact c.property

theorem polynomial_model_denominator (k : Type*) [Field k] {L ι : Type*} [Field L]
    [Algebra k[X] L] [Algebra (RatFunc k) L] [IsScalarTower k[X] (RatFunc k) L]
    [Algebra.IsAlgebraic (RatFunc k) L] [Fintype ι] (x : ι → L) :
    ∃ b : integralClosure k[X] L, b ≠ 0 ∧
      ∀ i, (b : L) * x i ∈ integralClosure k[X] L := by
  obtain ⟨b, hb, h⟩ := model_denominator k[X] (RatFunc k) Finset.univ x
  exact ⟨b, hb, fun i => h i (Finset.mem_univ _)⟩

end Q484.Crystal
