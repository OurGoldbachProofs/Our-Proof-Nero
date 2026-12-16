import Q484.Division.Fiber
import Q484.Division.Inertia
import Q484.Division.Prime
import Q484.Division.Roots

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Q484.Division
open Q484.Geometry Q484.Readout

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [NumberField K]
    [CharZero Ω] [IsAlgClosed Ω] [Normal K Ω]
    {A : AbelianVariety K} {N : ℕ}

theorem level_unramified (E : VectorExtension A) (R : E.points)
    (S : Finset ℕ) (hMilne : milneDivisionInertia (A := A) (E.project _ R) S)
    (hN : 0 < N) (Q : fieldRows E.total Ω)
    (hQ : N • Q = restrictPoints E.total (fieldPointArrow K Ω) R)
    (L : IntermediateField K Ω) [NumberField L] [IsGalois K L]
    (he : L = levelField N Q) : unramifiedOutside K L (S ∪ N.primeFactors) := by
  have fixed (σ : Ω ≃ₐ[K] Ω) : σ • (N • Q) = N • Q := by
    rw [hQ]
    exact smul_extendPoints σ R
  have hp : L = levelField N (E.project _ Q) := by
    rw [he]
    unfold levelField
    rw [divStabilizer_project E hN Q fixed]
  have hm : N • E.project _ Q =
      restrictPoints A.variety (fieldPointArrow K Ω) (E.project _ R) := by
    rw [← map_nsmul, hQ, project_restrict]
  apply unramifiedOutside_of_inertia
  intro q hq hqS v hv hvq w hw hwv σ hσ
  have hS : q ∉ S := fun h => hqS (Finset.mem_union_left _ h)
  have hn : q ∉ N.primeFactors := fun h => hqS (Finset.mem_union_right _ h)
  have hd : ¬ q ∣ N := fun h => hn (Nat.mem_primeFactors.mpr ⟨hq, h, hN.ne'⟩)
  exact level_kernel_of_fiber (A := A) (E.project _ R) _ hm L hp σ
    (hMilne L N hN q hq hS hd v hv hvq w hw hwv σ hσ)
    (inertia_fix_nth_roots w (natCast_notMem_above hN hq hn v hvq w hwv) σ hσ)

theorem level_growth (E : VectorExtension A) (R : E.points)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (hMilne : milneDivisionInertia (A := A) (E.project _ R) S)
    (hN : 0 < N) (Q : fieldRows E.total Ω)
    (hQ : N • Q = restrictPoints E.total (fieldPointArrow K Ω) R)
    (L : IntermediateField K Ω) [NumberField L] [IsGalois K L]
    (he : L = levelField N Q) (b : ℕ) (hd : Module.finrank K L ≤ N ^ b)
    (hFW : fwDifferentBound K L (S ∪ N.primeFactors)) :
    (Module.finrank ℚ L : ℝ) + rootDiscr L ≤ divisionBoundConstant K S * (N : ℝ) ^ (b + 1) :=
  division_bound_of_unramified K L S N b hN hd inferInstance hS
    (level_unramified E R S hMilne hN Q hQ L he) hFW

end Q484.Division

