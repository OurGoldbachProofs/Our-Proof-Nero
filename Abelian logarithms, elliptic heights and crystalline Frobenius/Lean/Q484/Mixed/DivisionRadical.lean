import Q484.Mixed.VectorTower
import Q484.Mixed.TowerCompose

open Q484.Geometry Q484.Readout CategoryTheory
open scoped CategoryTheory.MonObj

namespace Q484.Mixed

theorem division_over_radical {K Ω T : Type} [Field K] [Field Ω] [Algebra K Ω]
    {A : AbelianVariety K} (E : VectorExtension A) (R : E.points × Additive (T → Kˣ))
    {D F : IntermediateField K Ω} (hDF : D ≤ F) (N : ℕ)
    (hE : ∀ y, N • y = 0 → ∃ x, towerPoints K D Ω E.total x = y)
    (hμ : ∀ z : Ω, z ^ N = 1 → z ∈ D)
    (hQ : ∃ x, N • towerPoints K D Ω E.total x =
      restrictPoints E.total (fieldPointArrow K Ω) R.1)
    (z : T → Fˣ) (hz : ∀ i, z i ^ N = Units.map (algebraMap K F).toMonoidHom (R.2.toMul i)) :
    (∃ Q : vectorPoints E T F, N • Q = vectorMarked E T R) ∧
    (∀ y, N • y = 0 → ∃ x, towerPoints K F Ω E.total x = y) ∧
    (∀ t : Ωˣ, t ^ N = 1 → ∃ u : Fˣ, Units.map (algebraMap F Ω).toMonoidHom u = t) := by
  refine ⟨?_, fun y hy => towerPoints_mono hDF E.total (hE y hy), ?_⟩
  · obtain ⟨q, hq⟩ := hQ
    obtain ⟨x, hx⟩ := towerPoints_mono hDF E.total
      (show ∃ x, towerPoints K D Ω E.total x = towerPoints K D Ω E.total q from ⟨q, rfl⟩)
    refine ⟨(x, Additive.ofMul z), Prod.ext ?_ ?_⟩
    · change N • x = (vectorMarked E T (L := F) R).1
      apply towerPoints_injective K F Ω E.total
      rw [map_nsmul, hx, hq]
      exact (congrArg Prod.fst (vectorTower_marked E T F Ω R)).symm
    · apply Additive.toMul.injective
      change z ^ N = fun i => Units.map (algebraMap K F).toMonoidHom (R.2.toMul i)
      funext i
      exact hz i
  · intro t ht
    have hm : (t : Ω) ∈ F := hDF (hμ _ (by rw [← Units.val_pow_eq_pow_val, ht]; rfl))
    let x : F := ⟨t, hm⟩
    have hx : x ≠ 0 := fun h => t.ne_zero (congrArg (fun y : F => (y : Ω)) h)
    exact ⟨Units.mk0 x hx, Units.ext rfl⟩

end Q484.Mixed
