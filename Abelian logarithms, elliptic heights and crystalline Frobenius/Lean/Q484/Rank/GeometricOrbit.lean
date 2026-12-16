import Q484.Rank.BaireOrbit
import Q484.Rank.GeometricStable
import Q484.Rank.BaseStabilizer

namespace Q484.Rank
open Q484.Geometry
open scoped CategoryTheory.MonObj

theorem conjugateAdd_fix_iff {G X : Type*} [Group G] [AddCommGroup X]
    [DistribMulAction G X] (g : G) (s : AddMonoid.End X) :
    conjugateAdd g s = s ↔ ∀ x, s (g • x) = g • s x := by
  constructor
  · intro h x
    have hv := DFunLike.congr_fun h (g • x)
    change g • s (g⁻¹ • g • x) = s (g • x) at hv
    rw [inv_smul_smul] at hv
    exact hv.symm
  · intro h
    apply AddMonoidHom.ext
    intro x
    change g • s (g⁻¹ • x) = s x
    rw [← h, smul_inv_smul]

theorem geometric_conjugacy_finite (A : AbelianVariety ℚ) (K : Type)
    [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [Countable (geometricEndomorphisms A K)]

    (s : AddMonoid.End (A.pointsOver K)) (hs : s ∈ geometricEndomorphisms A K) :
    (Set.range (fun σ : K ≃ₐ[ℚ] K => conjugateAdd σ s)).Finite := by
  letI : IsAlgClosure ℚ K := ⟨inferInstance, inferInstance⟩
  letI : IsGalois ℚ K := by infer_instance
  apply finite_conjugateAdd_baire
  · simp only [conjugateAdd_fix_iff]
    exact baseStabilizer_closed K A s
  · have hc : (geometricEndomorphisms A K : Set (AddMonoid.End (A.pointsOver K))).Countable :=
      Set.countable_coe_iff.mp inferInstance
    apply hc.mono
    rintro _ ⟨σ, rfl⟩
    exact geometric_end_stable A K σ s hs

end Q484.Rank


