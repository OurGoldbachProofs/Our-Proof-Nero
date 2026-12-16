import Q484.Height.ColumnMinimal
import Q484.HeightGrid.OrbitCost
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

theorem minimal_orbit_cost_of_discr (m k : ℕ) [NeZero (m^k)] (q : fieldRows G Ω)
    (fixed : ∀ σ : Ω ≃ₐ[K] Ω, σ • ((m^k) • q) = (m^k) • q)
    (labelG : (I → ZMod (m^k)) →+ fieldRows G Ω)
    (ontoG : ∀ x, (m^k) • x = 0 → ∃ v, labelG v = x) (torsG : ∀ v, (m^k) • labelG v = 0)
    (labelB : (J → ZMod (m^k)) →+ fieldRows B Ω)
    (ontoB : ∀ x, (m^k) • x = 0 → ∃ v, labelB v = x) (torsB : ∀ v, (m^k) • labelB v = 0)
    (S : Finset ℕ) :
    let F := columnMinimal K Ω G B (m^k) q
    ∃ (_fin : FiniteDimensional K F) (_normal : Normal K F),
      letI : NumberField F := towerNumberField K F
      |(NumberField.discr F : ℝ)| ≤
        (rootDiscr K * (Module.finrank K F : ℝ) *
          ((∏ p ∈ S ∪ (m^k).primeFactors, p : ℕ) : ℝ)) ^ Module.finrank ℚ F →
      (Module.finrank ℚ F : ℝ) + rootDiscr F ≤ divisionBoundConstant K S * (m:ℝ)^
        (k * (Fintype.card I ^ 2 + Fintype.card I + 1 + (Fintype.card J ^ 2 + Fintype.card J + 1) + 1)) := by
  intro F
  obtain ⟨fin, normal, degree⟩ := column_minimal_degree K Ω G B (m^k) q fixed
    labelG ontoG torsG labelB ontoB torsB
  refine ⟨fin, normal, ?_⟩
  letI : NumberField F := towerNumberField K F
  letI : IsGalois K F := towerGalois K F
  intro hdisc
  rw [pow_mul, ← Nat.cast_pow]
  refine division_polynomial_bound K F S (m^k) _ (NeZero.pos _) degree ?_
  have hpos : 0 < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hn := rootDiscr_nonneg K
  unfold rootDiscr
  refine (Real.rpow_le_rpow (abs_nonneg _) hdisc (by positivity : 0 ≤ 1 / (Module.finrank ℚ F : ℝ))).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by exact mul_nonneg (mul_nonneg hn (Nat.cast_nonneg _)) (Nat.cast_nonneg _)),
    mul_one_div_cancel hpos.ne', Real.rpow_one]
  rfl

end Q484.Height


