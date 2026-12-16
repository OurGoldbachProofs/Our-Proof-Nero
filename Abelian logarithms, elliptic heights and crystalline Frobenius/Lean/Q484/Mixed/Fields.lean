import Q484.Mixed.BoundedStage

open Q484.Geometry Q484.Readout Q484.Division CategoryTheory NumberField Filter
open scoped CategoryTheory.MonObj

namespace Q484.Mixed

theorem mixed_fields {K T I : Type} [Field K] [NumberField K] [Fintype T] [Fintype I]
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω] [IsGalois K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (R : E.points × Additive (T → Kˣ)) (milne : A.MilneFiniteFlat)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (hgood : milneMarkedField (A := A) Ω (E.project _ R.1) S)
    (hFW : ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (T : Finset ℕ),
      fwDifferentBound K L T)
    (expE : (I → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) :
    let d := Fintype.card I ^ 2 + Fintype.card I + 1 + Fintype.card T
    ∃ B : Finset ℕ, (∀ q ∈ B, Nat.Prime q) ∧ ∀ N : ℕ, 0 < N →
      ∃ F : IntermediateField K Ω, ∃ _nf : NumberField F,
        FiniteDimensional K F ∧ Normal K F ∧
        Module.finrank K F ≤ N ^ d ∧ unramifiedOutside K F (B ∪ N.primeFactors) ∧
        (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤
          divisionBoundConstant K B * (N : ℝ) ^ (d + 1) ∧
        (∃ Q : vectorPoints E T F, N • Q = vectorMarked E T R) ∧
        (∀ y, N • y = 0 → ∃ x, towerPoints K F Ω E.total x = y) ∧
        (∀ t : Ωˣ, t ^ N = 1 → ∃ u : Fˣ, Units.map (algebraMap F Ω).toMonoidHom u = t) := by
  intro d
  obtain ⟨B, hb, ext⟩ := bounded_extension (Ω := Ω) E R S hS hFW
    (Fintype.card I ^ 2 + Fintype.card I + 1)
  refine ⟨B, hb, fun n hn => ?_⟩
  obtain ⟨D, nf, hf, hnormal, cover, roots, degree, unram, _⟩ :=
    division_fields Ω E R.1 (fun _ => n) (Eventually.of_forall fun _ => hn)
      milne S hS hgood hFW (LinearEquiv.refl ℂ (I → ℂ)) expE onto ker
  obtain ⟨r, ⟨he, _, hq⟩, hr, hd, hu⟩ := (cover.and (roots.and (degree.and unram))).exists
  letI := nf r
  letI := hf r
  letI := hnormal r
  obtain ⟨F, nfF, hfF, hnF, _, rest⟩ := ext (D r) n hn hd hu hr he hq
  exact ⟨F, nfF, hfF, hnF, rest⟩

end Q484.Mixed

