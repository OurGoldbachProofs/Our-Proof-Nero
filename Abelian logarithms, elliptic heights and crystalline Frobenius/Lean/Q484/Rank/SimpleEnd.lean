import Q484.Rank.EndEquivariant
import Q484.Rank.SimpleKernel

namespace Q484.Rank
open Q484.Geometry TopologicalSpace
open scoped CategoryTheory.MonObj

/-- §11. Rational endomorphisms commute with the geometric point action.
Simplicity is tested on closed connected Galois-stable subgroups. -/
theorem endRing_finite_ker_of_simple (A : AbelianVariety ℚ) (K : Type)
    [Field K] [Algebra ℚ K] [TopologicalSpace (A.pointsOver K)]
    [NoetherianSpace (A.pointsOver K)]
    (tr : ∀ a : A.pointsOver K, Continuous (fun y : A.pointsOver K => a + y))
    (inv : Continuous (fun y : A.pointsOver K => -y))
    (hc : ∀ σ : K ≃ₐ[ℚ] K, Continuous (fun y : A.pointsOver K => σ • y))
    (simple : ∀ H : AddSubgroup (A.pointsOver K), IsClosed (H : Set (A.pointsOver K)) →
      IsConnected (H : Set (A.pointsOver K)) →
      (∀ σ : K ≃ₐ[ℚ] K, ∀ y ∈ H, σ • y ∈ H) → H = ⊥ ∨ H = ⊤)
    (hclosed : ∀ s : endRing A K, IsClosed (s.val.ker : Set (A.pointsOver K))) :
    ∀ s : endRing A K, s ≠ 0 → Finite s.val.ker := by
  let action : (K ≃ₐ[ℚ] K) → A.pointsOver K ≃+ A.pointsOver K := fun σ =>
    { toFun := fun y => σ • y
      invFun := fun y => σ⁻¹ • y
      left_inv := fun y => inv_smul_smul σ y
      right_inv := fun y => smul_inv_smul σ y
      map_add' := fun y z => smul_add σ y z }
  intro s hs
  exact finite_ker_of_simple tr inv action hc simple s.val
    (fun h => hs (Subtype.ext h)) (hclosed s) (endRing_equivariant A K s)

end Q484.Rank
