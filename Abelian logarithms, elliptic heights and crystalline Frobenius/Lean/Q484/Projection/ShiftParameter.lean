import Q484.Projection.ShiftData
import Q484.Projection.ShiftCertificate

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
open Q484.Projection.ProjectiveChart Q484.AddChange MvPolynomial
open scoped CategoryTheory.MonObj Classical

namespace Q484.Projection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem finiteEquations {R : Type} [CommRing R] [IsNoetherianRing R]
    (Z : Set (PrimeSpectrum R)) (hZ : IsClosed Z) :
    ∃ (m : ℕ) (g : Fin m → R), ∀ (F : Type) [Field F] (φ : R →+* F),
      PrimeSpectrum.comap φ (⊥ : PrimeSpectrum F) ∈ Z ↔ ∀ b, φ (g b) = 0 := by
  obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).mp hZ
  obtain ⟨m, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (Ideal.fg_of_isNoetherianRing J)
  change Ideal.span (Set.range g) = J at hg
  refine ⟨m, g, ?_⟩
  intro F _ φ
  rw [hJ, ← hg, PrimeSpectrum.zeroLocus_span, PrimeSpectrum.mem_zeroLocus,
    Set.range_subset_iff]
  apply forall_congr'
  intro b
  change φ (g b) ∈ (⊥ : Ideal F) ↔ _
  exact Ideal.mem_bot

variable {I T K : Type} [Field K] [Fintype I] [Fintype T]

theorem shiftParameter_of_universal (A : AbelianVariety K)
    (e : A.variety.left ⟶ space I K) {D : Over (Spec (.of K))}
    (j : D ⟶ A.variety) (l : T → I) (P : ShiftUniversal A e l) :
    ∃ (m : ℕ) (H : Fin m → MvPolynomial (T × I) K),
      ∀ (F : Type) [Field F] [Algebra K F] (t : T → A.pointsOver F)
        (ht : ∀ r, (t r).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K (l r)),
        (Pi.lift (fun r => (t r).toMul)).left (⊥ : PrimeSpectrum F) ∈
          closure (Set.range (incidenceMap T j).left) ↔
        ∀ b, aeval (fun p : T × I => pivotRatios e (l p.1) (t p.1) (ht p.1) p.2)
          (H b) = 0 := by
  let u := Pi.lift P.u
  obtain ⟨m, g, hg⟩ := finiteEquations (R := MvPolynomial (T × I) K ⧸ P.J)
    (u.left ⁻¹' closure (Set.range (incidenceMap T j).left))
    (isClosed_closure.preimage u.left.continuous)
  choose H hH using fun b => Ideal.Quotient.mk_surjective (g b)
  refine ⟨m, H, ?_⟩
  intro F _ _ t ht
  obtain ⟨φ, hφ, hu⟩ := P.lift F t ht
  have heq : chartPull φ ≫ u = Pi.lift (fun r => (t r).toMul) := by
    apply Pi.hom_ext
    intro r
    simp only [u, Category.assoc, Pi.lift_comp_π, hu]
  rw [← heq]
  refine (hg F φ.toRingHom).trans ?_
  apply forall_congr'
  intro b
  change φ (g b) = 0 ↔ _
  rw [← hH b, hφ]

end Q484.Projection
