import Q473Plus.Lie.WeightIntegral
import Q473Plus.Lie.Sandwich

namespace Q473Plus.Lie
open Matrix
variable {p d : ℕ} [Fact p.Prime] {L : Type} [Field L] [Algebra ℚ_[p] L]
  (O : LocalIntegers p L) {V : Type} [CommRing V] (φ : O.V →+* V) (u : Fin d → O.V)

theorem weight_flat :
    ∃ x : Fin (Module.finrank ℚ_[p] L) → Fin d → ℤ_[p],
      Nearby.flat (φ.comp (algebraMap ℤ_[p] O.V)) (fun k => φ (O.basis k)) x =
        (fun i => φ (u i)) := by
  refine ⟨fun k i => O.basis.repr (u i) k,?_⟩
  funext i
  have h := congrArg φ (O.basis.sum_repr (u i))
  simp only [map_sum,Algebra.smul_def,map_mul] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem weight_map (A : Mat d p) (c : O.V)
    (h : A.map (algebraMap ℤ_[p] O.V) *ᵥ u = c • u) :
    A.map (φ.comp (algebraMap ℤ_[p] O.V)) *ᵥ (fun i => φ (u i)) =
      φ c • (fun i => φ (u i)) := by
  funext i
  simpa only [Matrix.mulVec,dotProduct,Matrix.map_apply,RingHom.comp_apply,
    Pi.smul_apply,smul_eq_mul,map_sum,map_mul] using congrArg φ (congrFun h i)

end Q473Plus.Lie
