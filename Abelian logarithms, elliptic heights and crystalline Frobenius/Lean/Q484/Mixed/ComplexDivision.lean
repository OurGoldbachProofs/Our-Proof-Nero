import Q484.Mixed.VectorEmbedding
import Q484.Mixed.TowerCover
import Q484.Readout.AnalyticRows
import Q484.Readout.MarkedFields

open Q484.Geometry Q484.Readout CategoryTheory
open scoped CategoryTheory.MonObj

namespace Q484.Mixed

theorem complex_division {K Ω I T : Type} [Field K] [Field Ω]
    [Algebra K Ω] [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    [IsAlgClosed Ω] [CharZero Ω]
    {A : AbelianVariety K} (E : VectorExtension A) (F : IntermediateField K Ω)
    (milne : A.MilneFiniteFlat) (R : E.points × Additive (T → Kˣ))
    (expE : (I → ℂ) →+ fieldRows E.total ℂ) (u : I ⊕ T → ℂ)
    (hu : complexProductExp expE u =
      vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ) (vectorMarked E T R))
    {N : ℕ} [NeZero N] (Q : vectorPoints E T F) (hq : N • Q = vectorMarked E T R)
    (he : ∀ y, N • y = 0 → ∃ x, towerPoints K F Ω E.total x = y)
    (hμ : ∀ z : Ωˣ, z ^ N = 1 → ∃ w : Fˣ, Units.map (algebraMap F Ω).toMonoidHom w = z) :
    ∃ P : vectorPoints E T F, N • P = vectorMarked E T R ∧
      vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
        (vectorTower E T F Ω P) = complexProductExp expE ((N : ℂ)⁻¹ • u) := by
  let k := vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
  let j := k.comp (vectorTower E T F Ω)
  have ki : Function.Injective k := vectorEmbedding_injective E T _ _ (complexTower_injective Ω E)
  have cover : ∀ t, N • t = 0 → ∃ a, j a = t := by
    intro t ht
    obtain ⟨y, hy⟩ := vectorEmbedding_algebraic E T (towerPoints K Ω ℂ E.total)
      (algebraMap Ω ℂ) (complex_torsion_of_milne Ω E milne N (Nat.pos_of_ne_zero (NeZero.ne N))) t ht
    have hyt : N • y = 0 := ki (by rw [map_nsmul, map_zero]; exact (congrArg (N • ·) hy).trans ht)
    obtain ⟨x, hx⟩ := vectorTower_cover E T F Ω he hμ y hyt
    exact ⟨x, (congrArg k hx).trans hy⟩
  have h : N • j Q = complexProductExp expE u := by
    rw [← map_nsmul, hq, hu]
    exact congrArg k (vectorTower_marked E T F Ω R)
  obtain ⟨P, hp, hP⟩ := choose_period_division j (ki.comp (vectorTower_injective E T F Ω))
    cover (complexProductExp expE) u Q h
  exact ⟨P, hp.trans hq, hP⟩

end Q484.Mixed
