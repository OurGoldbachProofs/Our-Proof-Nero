import Q484.Division.Marked
import Q484.Division.Restrict
import Q484.Division.Growth

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Q484.Division
open Q484.Geometry Q484.Readout

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [NumberField K]
    [CharZero Ω] [IsAlgClosed Ω] [IsGalois K Ω]
    {A : AbelianVariety K} {N : ℕ}

/-- Milne, Abelian Varieties (1986), Cor. 20.8, Rem. 20.9, pp. 147–148.
The base is Spec O_K with the bad places and places above n deleted.
Only the field of all preimages of one base point is used here. -/
def milneMarkedField (Ω : Type) [Field Ω] [Algebra K Ω]
    (P : schemePoints A.variety (fieldSource K)) (S : Finset ℕ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ Q : fieldRows A.variety Ω,
    n • Q = restrictPoints A.variety (fieldPointArrow K Ω) P →
    ∀ D : IntermediateField K Ω, ∀ [NumberField D],
      D = IntermediateField.fixedField (markedStabilizer K Ω n Q) →
        unramifiedOutside K D (S ∪ n.primeFactors)

theorem unramified_cyclotomic_compositum
    (P : schemePoints A.variety (fieldSource K)) (S : Finset ℕ)
    (hgood : milneMarkedField (A := A) Ω P S) (hN : 0 < N)
    (Q : fieldRows A.variety Ω)
    (hQ : N • Q = restrictPoints A.variety (fieldPointArrow K Ω) P)
    (L : IntermediateField K Ω) [NumberField L] [IsGalois K L] [FiniteDimensional K L]
    (he : L = levelField N Q) (hc : L.fixingSubgroup = divStabilizer K Ω N Q) :
    unramifiedOutside K L (S ∪ N.primeFactors) := by
  have fixed (σ : Ω ≃ₐ[K] Ω) : σ • (N • Q) = N • Q := by
    rw [hQ]
    exact smul_extendPoints σ P
  let D := IntermediateField.fixedField (markedStabilizer K Ω N Q)
  have hf : FiniteDimensional K (levelField N Q) := by rw [← he]; infer_instance
  have hc' : (levelField N Q).fixingSubgroup = divStabilizer K Ω N Q := he ▸ hc
  obtain ⟨hfin, hn, hd⟩ := markedField_of_closed_division fixed hc'
  have : FiniteDimensional K D := hfin
  have : Normal K D := hn
  have : NumberField D := by
    have : FiniteDimensional ℚ D := Module.Finite.trans K D
    constructor <;> infer_instance
  have : IsGalois K D := by constructor <;> infer_instance
  have hDL : D ≤ L := by rw [he]; exact markedField_le_divisionField
  have hu := hgood N hN Q hQ D rfl
  apply unramifiedOutside_of_inertia
  intro q hq hqS v hv hvq w hw hwv σ hσ
  have hfix := lift_fixes_unramified D L hDL _ hu q hq hqS v hv hvq w hw hwv σ hσ
  have hm : σ.liftNormal Ω ∈ markedStabilizer K Ω N Q := by
    rw [← hd]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr hfix
  have hnq : q ∉ N.primeFactors := fun h => hqS (Finset.mem_union_right _ h)
  refine level_kernel_of_fiber (A := A) P Q hQ L he σ ?_
    (inertia_fix_nth_roots w (natCast_notMem_above hN hq hnq v hvq w hwv) σ hσ)
  intro y hy
  apply towerPoints_injective K L Ω A.variety
  rw [← level_tower_action]
  exact (mem_markedStabilizer.mp hm) _ (by rw [← map_nsmul, hy, level_tower_base, hQ])

theorem marked_level_unramified (E : VectorExtension A) (R : E.points)
    (S : Finset ℕ) (hgood : milneMarkedField (A := A) Ω (E.project _ R) S)
    (hN : 0 < N) (Q : fieldRows E.total Ω)
    (hQ : N • Q = restrictPoints E.total (fieldPointArrow K Ω) R)
    (L : IntermediateField K Ω) [NumberField L] [IsGalois K L] [FiniteDimensional K L]
    (he : L = levelField N Q) (hc : L.fixingSubgroup = divStabilizer K Ω N Q) :
    unramifiedOutside K L (S ∪ N.primeFactors) := by
  have fixed (σ : Ω ≃ₐ[K] Ω) : σ • (N • Q) = N • Q := by
    rw [hQ]
    exact smul_extendPoints σ R
  have hp := divStabilizer_project E hN Q fixed
  refine unramified_cyclotomic_compositum (A := A) (E.project _ R) S hgood hN
    (E.project _ Q) ?_ L ?_ (hc.trans hp)
  · rw [← map_nsmul, hQ, project_restrict]
  · rw [he]; unfold levelField; rw [hp]

end Q484.Division
