import Q484.Height.ColumnMinimal
import Q484.HeightGrid.OrbitUnramified
import Q484.Upper.Tower

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division Q484.Upper

variable (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
  [CharZero Ω] [IsAlgClosed Ω] [IsGalois K Ω]
  [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]
  {I J : Type} [Fintype I] [Fintype J]

theorem minimal_orbit_unramified_cost (m k : ℕ) [NeZero (m^k)] (q : fieldRows G Ω)
    (fixed : ∀ σ : Ω ≃ₐ[K] Ω, σ • ((m^k) • q) = (m^k) • q)
    (labelG : (I → ZMod (m^k)) →+ fieldRows G Ω)
    (ontoG : ∀ x, (m^k) • x = 0 → ∃ v, labelG v = x) (torsG : ∀ v, (m^k) • labelG v = 0)
    (labelB : (J → ZMod (m^k)) →+ fieldRows B Ω)
    (ontoB : ∀ x, (m^k) • x = 0 → ∃ v, labelB v = x) (torsB : ∀ v, (m^k) • labelB v = 0)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    let F := columnMinimal K Ω G B (m^k) q
    ∃ (_fin : FiniteDimensional K F) (_normal : Normal K F),
      letI : NumberField F := towerNumberField K F
      unramifiedOutside K F (S ∪ (m^k).primeFactors) →

      (Module.finrank ℚ F : ℝ) + rootDiscr F ≤ divisionBoundConstant K S * (m:ℝ)^
        (k * (Fintype.card I ^ 2 + Fintype.card I + 1 + (Fintype.card J ^ 2 + Fintype.card J + 1) + 1)) := by
  intro F
  obtain ⟨fin, normal, degree⟩ := column_minimal_degree K Ω G B (m^k) q fixed
    labelG ontoG torsG labelB ontoB torsB
  refine ⟨fin, normal, ?_⟩
  letI : NumberField F := towerNumberField K F
  letI : IsGalois K F := towerGalois K F
  intro unram
  rw [pow_mul, ← Nat.cast_pow]
  exact orbit_division_cost K F S (m^k) _ (NeZero.pos _) degree hS unram

end Q484.Height

