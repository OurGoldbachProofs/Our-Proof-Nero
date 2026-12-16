import Q484.Readout.SchemeGrid
import Q484.Geometry.Universal

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj

namespace Q484.Readout
open Q484.Geometry

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {A : AbelianVariety K} {Idx V C : Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup C]

theorem period_choices (E : VectorExtension A) (N : ℕ → ℕ)
    (L : ℕ → Type) [∀ r, Field (L r)] [∀ r, Algebra K (L r)]
    [∀ r, Algebra (L r) Ω] [∀ r, IsScalarTower K (L r) Ω]
    (k : fieldRows E.total Ω →+ C) (kinj : Function.Injective k)
    (e : (Idx → ℂ) ≃ₗ[ℂ] V) (exp : V →+ C) (onto : Function.Surjective exp)
    (ker : ∀ z : Idx → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (avail : ∀ᶠ r in atTop, 0 < N r ∧
      (∀ b : fieldRows E.total Ω, N r • b = 0 → ∃ a, towerPoints K (L r) Ω E.total a = b) ∧
      (∀ c : C, N r • c = 0 → ∃ b, k b = c)) :
    ∃ label : ∀ r, (Idx → ZMod (N r)) →+ fieldRows E.total (L r),
      ∀ᶠ r in atTop,
        (∀ v, k (towerPoints K (L r) Ω E.total (label r v)) =
          periodValue (exp.comp e.toLinearMap.toAddMonoidHom) (N r) v) ∧
        Function.Injective (label r) ∧
        ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ v, label r v = t := by
  classical
  let valid := fun r => 0 < N r ∧
    (∀ b : fieldRows E.total Ω, N r • b = 0 → ∃ a, towerPoints K (L r) Ω E.total a = b) ∧
    (∀ c : C, N r • c = 0 → ∃ b, k b = c)
  have h (r : ℕ) : ∃ label : (Idx → ZMod (N r)) →+ fieldRows E.total (L r),
      valid r → (∀ v, k (towerPoints K (L r) Ω E.total (label v)) =
        periodValue (exp.comp e.toLinearMap.toAddMonoidHom) (N r) v) ∧
        Function.Injective label ∧
        ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ v, label v = t := by
    by_cases hv : valid r
    · letI : NeZero (N r) := ⟨hv.1.ne'⟩
      have hj := towerPoints_injective K (L r) Ω E.total
      obtain ⟨label, hl, hs, hi, _⟩ :=
        periodLabels_uniform (N r) _ hj hv.2.1 k kinj hv.2.2 e exp onto ker
      refine ⟨label, fun _ => ⟨hl, hi, ?_⟩⟩
      intro t ht
      obtain ⟨v, hv'⟩ := hs (towerPoints K (L r) Ω E.total t)
        (by rw [← map_nsmul, ht, map_zero])
      exact ⟨v, hj hv'⟩
    · exact ⟨0, fun hh => (hv hh).elim⟩
  choose label hl using h
  exact ⟨label, avail.mono fun r hr => hl r hr⟩

end Q484.Readout
