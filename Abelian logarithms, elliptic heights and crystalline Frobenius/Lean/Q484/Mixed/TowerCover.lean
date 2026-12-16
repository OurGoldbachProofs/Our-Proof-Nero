import Q484.Mixed.VectorTower

namespace Q484.Mixed

open Q484.Geometry Q484.Readout
open scoped CategoryTheory.MonObj

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    (T F L : Type) [Field F] [Field L] [Algebra K F] [Algebra K L]
    [Algebra F L] [IsScalarTower K F L]

/-- The finite layer contains every torsion label of the product as soon
as it contains the vector-extension torsion and the roots of unity. -/
theorem vectorTower_cover {N : ℕ}
    (coverE : ∀ y, N • y = 0 → ∃ x, towerPoints K F L E.total x = y)
    (coverμ : ∀ z : Lˣ, z ^ N = 1 → ∃ u : Fˣ,
      Units.map (algebraMap F L).toMonoidHom u = z) :
    ∀ y, N • y = 0 → ∃ x, vectorTower E T F L x = y := by
  intro y hy
  obtain ⟨p, hp⟩ := coverE y.1 (congrArg Prod.fst hy)
  have ht : y.2.toMul ^ N = 1 := by
    have h : N • y.2 = 0 := congrArg Prod.snd hy
    simpa using congrArg Additive.toMul h
  choose u hu using fun i => coverμ (y.2.toMul i) (by simpa using congrFun ht i)
  refine ⟨(p, Additive.ofMul u), Prod.ext hp ?_⟩
  apply Additive.toMul.injective
  exact funext hu

/-- The lifted labels themselves are killed by the same level. -/
theorem vectorTower_cover_torsion {N : ℕ}
    (coverE : ∀ y, N • y = 0 → ∃ x, towerPoints K F L E.total x = y)
    (coverμ : ∀ z : Lˣ, z ^ N = 1 → ∃ u : Fˣ,
      Units.map (algebraMap F L).toMonoidHom u = z)
    (y : vectorPoints E T L) (hy : N • y = 0) :
    ∃ x, N • x = 0 ∧ vectorTower E T F L x = y := by
  obtain ⟨x, hx⟩ := vectorTower_cover E T F L coverE coverμ y hy
  refine ⟨x, vectorTower_injective E T F L ?_, hx⟩
  rw [map_nsmul, hx, hy, map_zero]

end Q484.Mixed
