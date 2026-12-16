import Q484.AddSection.ArchDivision
import Q484.AddSection.FiniteDivision
import Q484.AddSection.FiniteTorsion

open CategoryTheory AlgebraicGeometry NumberField Filter
open scoped CategoryTheory.MonObj

namespace Q484.AddSection
open Q484.Geometry Q484.Main Q484.Projection.ProjectiveChart
set_option maxHeartbeats 2000000

/-- Fix the sections before choosing the point, the extension, or the place.
The same finite-place majorant controls torsion and all marked divisions. -/
theorem allPlaces {K I : Type} [Field K] [NumberField K] [Fintype I]
    {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom) :
    ∃ s : ∀ i, standardObject A e i ⟶ E.total,
      (∀ i, s i ≫ E.projection = standardMap A e i) ∧
      (∀ i (u : fieldSource K ⟶ standardObject A e i),
        u ≫ standardMap A e i = 1 → u ≫ s i = 1) ∧
      ∀ R : E.points, ∃ (C : ℝ) (B : FinitePlace K → ℝ),
      1 ≤ C ∧ (∀ v, 1 ≤ B v) ∧ (∀ᶠ v in cofinite, B v = 1) ∧
      (∀ [Algebra K ℂ] (Y : E.ambientPoints ℂ)
        (c : MaxChart e (E.project _ Y)) (n j : ℕ), 0 < n →
        n • Y = j • restrictPoints E.total (fieldPointArrow K ℂ) R →
        j ≤ n → ‖chartVector E e s Y c‖ ≤ C) ∧
      ∀ (v : FinitePlace K) (t : ℝ), 0 < t →
      ∀ (L : Type) [NormedField L] [IsUltrametricDist L] [Algebra K L],
        (∀ z : K, ‖algebraMap K L z‖ = (v z) ^ t) →
        ∀ (Y : E.ambientPoints L) (c : MaxChart e (E.project _ Y)) (n : ℕ),
          (n • Y = 0 → ‖n • chartVector E e s Y c‖ ≤ (B v) ^ t) ∧
          ∀ j : ℕ, 0 < n → n • Y = j • restrictPoints E.total (fieldPointArrow K L) R →
          ‖chartVector E e s Y c‖ ≤ (B v) ^ t / ‖(n : L)‖ := by
  obtain ⟨s, hs, hz⟩ := standardSections E e
  refine ⟨s, hs, hz, ?_⟩
  intro R
  obtain ⟨C, hC, harch⟩ := archDivision E e he s hs hz R
  obtain ⟨B, hB, hf, hd⟩ := finiteDivision E e he s hs hz R
  obtain ⟨D, hD, hg, htor⟩ := finiteTorsion E e s he hs hz
  refine ⟨C, fun v => max (B v) (D v), hC, fun v => (hB v).trans (le_max_left _ _),
    ?_, harch, ?_⟩
  · filter_upwards [hf, hg] with v hv hw
    simp only [hv, hw, max_self]
  intro v t ht L _ _ _ hv Y c n
  constructor
  · intro hy
    exact (htor v t ht L hv Y c n hy).trans
      (Real.rpow_le_rpow (zero_le_one.trans (hD v)) (le_max_right _ _) ht.le)
  · intro j hn hy
    exact (hd v t ht L hv Y c n j hn hy).trans
      (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (zero_le_one.trans (hB v)) (le_max_left _ _) ht.le) (norm_nonneg _))

end Q484.AddSection
