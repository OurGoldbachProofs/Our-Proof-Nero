import Q484.Mixed.BoundedSequence

open Q484.Geometry Q484.Readout Q484.Division CategoryTheory NumberField Filter
open scoped CategoryTheory.MonObj

namespace Q484.Quant
open Q484.Mixed

theorem bounded_division_sequence {K I : Type} [Field K] [NumberField K] [Fintype I]
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω] [IsGalois K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (R : E.points) (milne : A.MilneFiniteFlat)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (hgood : milneMarkedField (A := A) Ω (E.project _ R) S)
    (hFW : ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (T : Finset ℕ),
      fwDifferentBound K L T)
    (expE : (I → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (N : ℕ → ℕ) (hN : ∀ᶠ r in atTop, 0 < N r) :
    let d := Fintype.card I ^ 2 + Fintype.card I + 1
    ∃ B : Finset ℕ, (∀ q ∈ B, Nat.Prime q) ∧
    ∃ F : ℕ → IntermediateField K Ω, ∃ _nf : ∀ r, NumberField (F r),
      (∀ r, FiniteDimensional K (F r)) ∧ (∀ r, Normal K (F r)) ∧
      ∃ Q : ∀ r, fieldRows E.total (F r), ∀ᶠ r in atTop,
        Module.finrank K (F r) ≤ N r ^ d ∧ unramifiedOutside K (F r) (B ∪ (N r).primeFactors) ∧
        (Module.finrank ℚ (F r) : ℝ) + Q484.Division.rootDiscr (F r) ≤
          divisionBoundConstant K B * (N r : ℝ) ^ (d + 1) ∧
        N r • Q r = restrictPoints E.total (fieldPointArrow K (F r)) R ∧
        (∀ y, N r • y = 0 → ∃ x, towerPoints K (F r) Ω E.total x = y) ∧
        (∀ t : Ωˣ, t ^ N r = 1 → ∃ u : (F r)ˣ,
          Units.map (algebraMap (F r) Ω).toMonoidHom u = t) := by
  intro d
  obtain ⟨B, hb, F, nf, hf, hn, Q, hQ⟩ :=
    bounded_sequence (T := Empty) Ω E (R, 0) milne S hS hgood hFW expE onto ker N hN
  refine ⟨B, hb, F, nf, hf, hn, fun r => (Q r).1, ?_⟩
  filter_upwards [hQ] with r hr
  obtain ⟨hd, hu, hdisc, heq, ht, hμ⟩ := hr
  refine ⟨?_, hu, ?_, ?_, ht, hμ⟩
  · simpa [d] using hd
  · simpa [d] using hdisc
  · have h := congrArg Prod.fst heq
    rw [Prod.smul_fst] at h
    exact h

end Q484.Quant
