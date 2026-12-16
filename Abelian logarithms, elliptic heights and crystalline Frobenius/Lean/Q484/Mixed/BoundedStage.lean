import Q484.Mixed.RadicalField
import Q484.Mixed.DivisionRadical
import Q484.Mixed.PrimeSupport
import Q484.Division.Fields

open Q484.Geometry Q484.Readout Q484.Division CategoryTheory NumberField
open scoped CategoryTheory.MonObj

namespace Q484.Mixed

theorem bounded_extension {K Ω T : Type} [Field K] [Field Ω] [NumberField K]
    [Algebra K Ω] [IsGalois K Ω] [IsAlgClosed Ω] [Fintype T]
    {A : AbelianVariety K} (E : VectorExtension A)
    (R : E.points × Additive (T → Kˣ))
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (hFW : ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (T : Finset ℕ),
      fwDifferentBound K L T) (d : ℕ) :
    ∃ B : Finset ℕ, (∀ q ∈ B, Nat.Prime q) ∧
      ∀ (D : IntermediateField K Ω) [NumberField D] [Normal K D] [FiniteDimensional K D]
        (N : ℕ), 0 < N → Module.finrank K D ≤ N ^ d →
      unramifiedOutside K D (S ∪ N.primeFactors) →
      (∀ z : Ω, z ^ N = 1 → z ∈ D) →
      (∀ y, N • y = 0 → ∃ x, towerPoints K D Ω E.total x = y) →
      (∃ x, N • towerPoints K D Ω E.total x =
        restrictPoints E.total (fieldPointArrow K Ω) R.1) →
      ∃ F : IntermediateField K Ω, ∃ _nf : NumberField F,
        FiniteDimensional K F ∧ Normal K F ∧ D ≤ F ∧
        Module.finrank K F ≤ N ^ (d + Fintype.card T) ∧
        unramifiedOutside K F (B ∪ N.primeFactors) ∧
        (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤
          divisionBoundConstant K B * (N : ℝ) ^ (d + Fintype.card T + 1) ∧
        (∃ Q : vectorPoints E T F, N • Q = vectorMarked E T R) ∧
        (∀ y, N • y = 0 → ∃ x, towerPoints K F Ω E.total x = y) ∧
        (∀ t : Ωˣ, t ^ N = 1 → ∃ u : Fˣ, Units.map (algebraMap F Ω).toMonoidHom u = t) := by
  obtain ⟨b, c, B, ha, hB, hex⟩ := primeSupport R.2.toMul
  have primes : ∀ q ∈ S ∪ B, Nat.Prime q := by
    intro q hq
    exact (Finset.mem_union.mp hq).elim (hS q) (hB q)
  refine ⟨S ∪ B, primes, ?_⟩
  intro D _ _ _ N hn hd hu hμ he hq
  obtain ⟨F, nf, hf, hnormal, hDF, hdeg, hun, z, hz⟩ :=
    radical_field D S B N hn hu hμ R.2.toMul b c (fun i => (ha i).2.2) hex
  have bound : Module.finrank K F ≤ N ^ (d + Fintype.card T) := by
    rw [pow_add]
    exact hdeg.trans (Nat.mul_le_mul_right _ hd)
  have hg : IsGalois K F := by constructor <;> infer_instance
  refine ⟨F, nf, hf, hnormal, hDF, bound, hun, ?_,
    division_over_radical E R hDF N he hμ hq z hz⟩
  exact division_bound_of_unramified K F (S ∪ B) N _ hn bound hg primes hun (hFW F _)

end Q484.Mixed

