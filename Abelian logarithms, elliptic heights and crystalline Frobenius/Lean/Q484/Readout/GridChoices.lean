import Q484.Readout.PeriodChoices

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj

namespace Q484.Readout
open Q484.Geometry

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {A : AbelianVariety K} {Idx V C : Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup C]

theorem grid_choices (E : VectorExtension A) (R : E.points) (N : ℕ → ℕ)
    (L : ℕ → Type) [∀ r, Field (L r)] [∀ r, Algebra K (L r)]
    [∀ r, Algebra (L r) Ω] [∀ r, IsScalarTower K (L r) Ω]
    (k : fieldRows E.total Ω →+ C) (kinj : Function.Injective k)
    (e : (Idx → ℂ) ≃ₗ[ℂ] V) (exp : V →+ C) (onto : Function.Surjective exp)
    (ker : ∀ z : Idx → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (avail : ∀ᶠ r in atTop, 0 < N r ∧
      (∀ b : fieldRows E.total Ω, N r • b = 0 → ∃ a, towerPoints K (L r) Ω E.total a = b) ∧
      (∀ c : C, N r • c = 0 → ∃ b, k b = c))
    (div : ∀ᶠ r in atTop, ∃ q : fieldRows E.total (L r),
      N r • towerPoints K (L r) Ω E.total q = restrictPoints E.total (fieldPointArrow K Ω) R) :
    ∃ Q : ∀ r, fieldRows E.total (L r),
    ∃ label : ∀ r, (Idx → ZMod (N r)) →+ fieldRows E.total (L r),
      (∀ᶠ r in atTop, ∀ v, k (towerPoints K (L r) Ω E.total (label r v)) =
        periodValue (exp.comp e.toLinearMap.toAddMonoidHom) (N r) v) ∧
      ∀ᶠ r in atTop,
        N r • towerPoints K (L r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) R ∧
        Function.Injective (label r) ∧
        ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ v, label r v = t := by
  classical
  obtain ⟨label, hl⟩ := period_choices E N L k kinj e exp onto ker avail
  let D := fun r (q : fieldRows E.total (L r)) =>
    N r • towerPoints K (L r) Ω E.total q = restrictPoints E.total (fieldPointArrow K Ω) R
  let Q := fun r => if h : ∃ q, D r q then h.choose else 0
  refine ⟨Q, label, hl.mono fun _ h => h.1, ?_⟩
  filter_upwards [hl, div] with r hr hq
  refine ⟨?_, hr.2⟩
  change D r (Q r)
  dsimp only [Q]
  rw [dif_pos hq]
  exact hq.choose_spec

end Q484.Readout
