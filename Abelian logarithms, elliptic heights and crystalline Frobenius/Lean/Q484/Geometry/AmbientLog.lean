import Q484.Geometry.AmbientCoord
import Q484.Geometry.SectionExtension

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.Geometry.VectorExtension
noncomputable section
variable {K L : Type} [Field K] [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {ρ : Type} [Fintype ρ]
    (C : E.parameters ρ)

attribute [local instance] ambientTopology

theorem ambientCoord_extend (x : E.points) :
    E.ambientCoord C (restrictPoints E.total (fieldPointArrow K L) x) =
      E.parameterValues C x := by
  let i := restrictPoints E.total (fieldPointArrow K L)
  have he : (i x).toMul.left (⊥ : PrimeSpectrum L) = pointSupport E.total x.toMul := by
    change x.toMul.left ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) = _
    exact congrArg x.toMul.left (Subsingleton.elim (α := PrimeSpectrum K) _ _)
  unfold ambientCoord parameterValues
  split_ifs with h h' h'
  · funext j
    exact C.eval_fieldPointArrow (L := L) x.toMul h h' j
  · exact (h' (he ▸ h)).elim
  · exact (h (he.symm ▸ h')).elim
  · rfl

theorem normalizedLog_of_ambient_law_cover [CharZero L] [CompleteSpace L]
    [IsUltrametricDist (ρ → L)]
    (p : ℕ) (hp : 0 < p) (hc : ‖(p : L)‖ < 1)
    (integral : ∀ m : ℕ, ‖(m : L)‖ ≤ 1) (good : E.goodParameters C)
    (basis : ∀ W ∈ 𝓝 (0 : E.ambientPoints L), ∃ B : AddSubgroup (E.ambientPoints L),
      IsOpen (B : Set (E.ambientPoints L)) ∧ (B : Set (E.ambientPoints L)) ⊆ W)
    (cover : ∀ H : AddSubgroup (E.ambientPoints L), IsOpen (H : Set (E.ambientPoints L)) →
      ∀ x : E.points, ∃ n : ℕ, 0 < n ∧ n • restrictPoints E.total (fieldPointArrow K L) x ∈ H)
    (F : (ρ → L) × (ρ → L) → (ρ → L)) (ha : AnalyticAt L F 0)
    (hl : ∀ᶠ x : ρ → L in 𝓝 0, F (x,0) = x)
    (hr : ∀ᶠ x : ρ → L in 𝓝 0, F (0,x) = x)
    (law : ∀ᶠ z : E.ambientPoints L × E.ambientPoints L in 𝓝 0,
      E.ambientCoord C (z.1 + z.2) = F (E.ambientCoord C z.1,E.ambientCoord C z.2)) :
    ∃ log : E.points →+ (ρ → L), E.normalizedLog p C log := by
  let i := restrictPoints E.total (fieldPointArrow K L)
  have hz : E.ambientCoord C (0 : E.ambientPoints L) = 0 := by
    rw [← map_zero i, ambientCoord_extend]
    funext j
    rw [parameterValues, dite_eq_left C.he]
    exact (congrArg (algebraMap K L) (good.1 j)).trans (map_zero _)
  have he : (0 : E.ambientPoints L).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U := by
    rw [← map_zero i]
    change (0 : E.points).toMul.left ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) ∈ C.U
    rw [Subsingleton.elim ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) (⊥ : PrimeSpectrum K)]
    exact C.he
  exact logarithm_of_analytic_addition (E.parameterValues C) p hp hc integral F ha
    hl.self_of_nhds (addition_derivative ha hl hr)
    (small_analytic_subgroups_cover i _ (E.ambientCoord C) (E.ambientCoord_extend C)
      (E.ambientCoord_continuousAt C 0 he) hz basis cover F law)

theorem normalizedLog_of_ambient_law [CharZero L] [CompleteSpace L]
    [IsUltrametricDist (ρ → L)] [IsTopologicalAddGroup (E.ambientPoints L)]
    (p : ℕ) (hp : 0 < p) (hc : ‖(p : L)‖ < 1)
    (integral : ∀ m : ℕ, ‖(m : L)‖ ≤ 1) (good : E.goodParameters C)
    (basis : ∀ W ∈ 𝓝 (0 : E.ambientPoints L), ∃ B : AddSubgroup (E.ambientPoints L),
      IsOpen (B : Set (E.ambientPoints L)) ∧ (B : Set (E.ambientPoints L)) ⊆ W)
    (compact : ∀ x : E.points, ∃ B : AddSubgroup (E.ambientPoints L),
      IsCompact (B : Set (E.ambientPoints L)) ∧ restrictPoints E.total (fieldPointArrow K L) x ∈ B)
    (F : (ρ → L) × (ρ → L) → (ρ → L)) (ha : AnalyticAt L F 0)
    (hl : ∀ᶠ x : ρ → L in 𝓝 0, F (x,0) = x)
    (hr : ∀ᶠ x : ρ → L in 𝓝 0, F (0,x) = x)
    (law : ∀ᶠ z : E.ambientPoints L × E.ambientPoints L in 𝓝 0,
      E.ambientCoord C (z.1 + z.2) = F (E.ambientCoord C z.1,E.ambientCoord C z.2)) :
    ∃ log : E.points →+ (ρ → L), E.normalizedLog p C log := by
  exact normalizedLog_of_ambient_law_cover E C p hp hc integral good basis
    (positive_cover_of_compact (restrictPoints E.total (fieldPointArrow K L)) compact) F ha hl hr law

end
end Q484.Geometry.VectorExtension

