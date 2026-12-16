import Q484.Readout.GridChoices

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj

namespace Q484.Readout
open Q484.Geometry

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {A : AbelianVariety K} {Idx V C : Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup C]

theorem marked_grid_choices (E : VectorExtension A) (R : E.points) (N : ℕ → ℕ)
    (L : ℕ → Type) [∀ r, Field (L r)] [∀ r, Algebra K (L r)]
    [∀ r, Algebra (L r) Ω] [∀ r, IsScalarTower K (L r) Ω]
    (k : fieldRows E.total Ω →+ C) (kinj : Function.Injective k)
    (e : (Idx → ℂ) ≃ₗ[ℂ] V) (exp : V →+ C) (onto : Function.Surjective exp)
    (ker : ∀ z : Idx → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (u : V) (hu : exp u = k (restrictPoints E.total (fieldPointArrow K Ω) R))
    (avail : ∀ᶠ r in atTop, 0 < N r ∧
      (∀ b : fieldRows E.total Ω, N r • b = 0 → ∃ a, towerPoints K (L r) Ω E.total a = b) ∧
      (∀ c : C, N r • c = 0 → ∃ b, k b = c))
    (div : ∀ᶠ r in atTop, ∃ q : fieldRows E.total (L r),
      N r • towerPoints K (L r) Ω E.total q = restrictPoints E.total (fieldPointArrow K Ω) R) :
    ∃ Q : ∀ r, fieldRows E.total (L r),
    ∃ label : ∀ r, (Idx → ZMod (N r)) →+ fieldRows E.total (L r),
      (∀ᶠ r in atTop, k (towerPoints K (L r) Ω E.total (Q r)) = exp ((N r : ℂ)⁻¹ • u)) ∧
      (∀ᶠ r in atTop, ∀ v, k (towerPoints K (L r) Ω E.total (label r v)) =
        periodValue (exp.comp e.toLinearMap.toAddMonoidHom) (N r) v) ∧
      ∀ᶠ r in atTop,
        N r • towerPoints K (L r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) R ∧
        Function.Injective (label r) ∧
        ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ v, label r v = t := by
  classical
  obtain ⟨Q, label, hl, hQ⟩ := grid_choices E R N L k kinj e exp onto ker avail div
  let target := fun r => exp ((N r : ℂ)⁻¹ • u)
  let good := fun r (q : fieldRows E.total (L r)) =>
    k (towerPoints K (L r) Ω E.total q) = target r
  have hex : ∀ᶠ r in atTop, ∃ q, good r q := by
    filter_upwards [avail, hQ] with r hr hq
    have hn : (N r : ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
    have ht : N r • target r = k (restrictPoints E.total (fieldPointArrow K Ω) R) := by
      unfold target
      rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ hn, hu]
    have hdiff : N r • (target r - k (towerPoints K (L r) Ω E.total (Q r))) = 0 := by
      rw [smul_sub, ht, ← map_nsmul, hq.1, sub_self]
    obtain ⟨b, hb⟩ := hr.2.2 _ hdiff
    have hbt : N r • b = 0 := kinj (by rw [map_nsmul, hb, hdiff, map_zero])
    obtain ⟨a, ha⟩ := hr.2.1 b hbt
    exact ⟨a + Q r, by unfold good; rw [map_add, ha, map_add, hb, sub_add_cancel]⟩
  let q := fun r => if h : ∃ x, good r x then h.choose else 0
  have hgood : ∀ᶠ r in atTop, good r (q r) := by
    filter_upwards [hex] with r hr
    dsimp only [q]
    rw [dif_pos hr]
    exact hr.choose_spec
  refine ⟨q, label, hgood, hl, ?_⟩
  filter_upwards [avail, hQ, hgood] with r hr hq hg
  refine ⟨kinj ?_, hq.2⟩
  have hn : (N r : ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
  unfold good target at hg
  rw [map_nsmul, hg, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ hn, hu]

end Q484.Readout
