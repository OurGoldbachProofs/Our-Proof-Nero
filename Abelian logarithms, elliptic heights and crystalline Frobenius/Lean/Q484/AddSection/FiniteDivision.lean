import Q484.AddSection.BaseBound
import Q484.AddSection.BaseVector
import Q484.AddSection.Multiple
import Q484.AddBounds.VectorPower

open CategoryTheory AlgebraicGeometry NumberField Filter
open scoped CategoryTheory.MonObj

namespace Q484.AddSection
open Q484.Geometry Q484.Main Q484.AddBounds Q484.Projection.ProjectiveChart

set_option maxHeartbeats 1800000

/-- The same finite-place majorant works on every maximal chart and for
all positive powers of the base absolute value. -/
theorem finiteDivision {K I : Type} [Field K] [NumberField K] [Fintype I]
    {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (hs0 : ∀ i (u : fieldSource K ⟶ standardObject A e i),
      u ≫ standardMap A e i = 1 → u ≫ s i = 1) (R : E.points) :
    ∃ B : FinitePlace K → ℝ, (∀ v, 1 ≤ B v) ∧ (∀ᶠ v in cofinite, B v = 1) ∧
      ∀ (v : FinitePlace K) (t : ℝ), 0 < t →
      ∀ (L : Type) [NormedField L] [IsUltrametricDist L] [Algebra K L],
        (∀ z : K, ‖algebraMap K L z‖ = (v z) ^ t) →
        ∀ (Y : E.ambientPoints L) (c : MaxChart e (E.project _ Y)) (n j : ℕ),
          0 < n → n • Y = j • restrictPoints E.total (fieldPointArrow K L) R →
          ‖chartVector E e s Y c‖ ≤ (B v) ^ t / ‖(n : L)‖ := by
  obtain ⟨B, hB, hBf, h⟩ := standard_vector_power E e he s hs
  obtain ⟨D, _, hDf, hd⟩ := baseFiniteBound (baseVector E e s R)
  refine ⟨fun v => max (B v) (D v), fun v => (hB v).trans (le_max_left _ _), ?_, ?_⟩
  · filter_upwards [hBf, hDf] with v hv hw
    simp only [hv, hw, max_self]
  intro v t ht L inst ult alg hv Y c n j hn hx
  have : CharZero L := by
    constructor
    intro a b hab
    apply Nat.cast_injective (R := K)
    apply (algebraMap K L).injective
    rwa [map_natCast, map_natCast]
  have hb : 0 ≤ B v := zero_le_one.trans (hB v)
  have hm : 0 ≤ max (B v) (D v) := hb.trans (le_max_left _ _)
  let r := restrictPoints E.total (fieldPointArrow K L) R
  refine (chart_ultra E e s hs0 (Real.rpow_nonneg hb t) (h v t ht L hv)
    Y c r n j hn hx).trans (div_le_div_of_nonneg_right ?_ (norm_nonneg _))
  refine max_le (Real.rpow_le_rpow hb (le_max_left _ _) ht.le) ?_
  apply (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hm t)).mpr
  intro d
  let a := chosenChart e (E.project _ r)
  have ha : defaultVector E e s r d = algebraMap K L (baseVector E e s R a.idx d) :=
    baseVector_apply E e s R hs a.idx a.mem d
  rw [ha, hv]
  exact Real.rpow_le_rpow (apply_nonneg v _) ((hd v a.idx d).trans (le_max_right _ _)) ht.le

end Q484.AddSection
