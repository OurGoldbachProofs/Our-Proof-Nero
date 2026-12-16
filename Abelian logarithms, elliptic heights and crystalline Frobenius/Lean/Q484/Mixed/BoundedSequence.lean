import Q484.Mixed.Fields

open Q484.Geometry Q484.Readout Q484.Division CategoryTheory NumberField Filter
open scoped CategoryTheory.MonObj

namespace Q484.Mixed

theorem bounded_sequence {K T I : Type} [Field K] [NumberField K] [Fintype T] [Fintype I]
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω] [IsGalois K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (R : E.points × Additive (T → Kˣ)) (milne : A.MilneFiniteFlat)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (hgood : milneMarkedField (A := A) Ω (E.project _ R.1) S)
    (hFW : ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (T : Finset ℕ),
      fwDifferentBound K L T)
    (expE : (I → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (N : ℕ → ℕ) (hN : ∀ᶠ r in atTop, 0 < N r) :
    let d := Fintype.card I ^ 2 + Fintype.card I + 1 + Fintype.card T
    ∃ B : Finset ℕ, (∀ q ∈ B, Nat.Prime q) ∧
    ∃ F : ℕ → IntermediateField K Ω, ∃ _nf : ∀ r, NumberField (F r),
      (∀ r, FiniteDimensional K (F r)) ∧ (∀ r, Normal K (F r)) ∧
      ∃ Q : ∀ r, vectorPoints E T (F r), ∀ᶠ r in atTop,
        Module.finrank K (F r) ≤ N r ^ d ∧ unramifiedOutside K (F r) (B ∪ (N r).primeFactors) ∧
        (Module.finrank ℚ (F r) : ℝ) + Q484.Division.rootDiscr (F r) ≤
          divisionBoundConstant K B * (N r : ℝ) ^ (d + 1) ∧
        N r • Q r = vectorMarked E T R ∧
        (∀ y, N r • y = 0 → ∃ x, towerPoints K (F r) Ω E.total x = y) ∧
        (∀ t : Ωˣ, t ^ N r = 1 → ∃ u : (F r)ˣ,
          Units.map (algebraMap (F r) Ω).toMonoidHom u = t) := by
  intro d
  obtain ⟨B, hb, h⟩ := mixed_fields Ω E R milne S hS hgood hFW expE onto ker
  let m (r : ℕ) := max (N r) 1
  choose F nf hf hn hd hu hdis hq he hμ using
    fun r => h (m r) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
  choose Q hQ using hq
  refine ⟨B, hb, F, nf, hf, hn, Q, ?_⟩
  filter_upwards [hN] with r hr
  have eq : m r = N r := max_eq_left hr
  rw [← eq]
  exact ⟨hd r, hu r, hdis r, hQ r, he r, hμ r⟩

end Q484.Mixed

