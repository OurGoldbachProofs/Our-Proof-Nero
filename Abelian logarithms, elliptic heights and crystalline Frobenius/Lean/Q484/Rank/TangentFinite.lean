import Q484.Rank.TangentAction
import Q484.Rank.FaithfulRows

namespace Q484.Rank
open Q484.Geometry
open scoped CategoryTheory.MonObj

theorem tangent_finite {S V : Type*} [Ring S] [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (t : S →+* Module.End ℚ V) (ht : Function.Injective t) :
    FiniteDimensional ℚ (TensorProduct ℤ ℚ S) := by
  apply FiniteDimensional.of_injective (tangentAction t).toLinearMap
  intro x y he
  change tangentAction t x = tangentAction t y at he
  obtain ⟨n, hn, s, hs⟩ := rationalTensor_denominator (x-y)
  have hz : s = 0 := by
    apply ht
    rw [← tangentAction_integral, ← hs, map_zsmul, map_sub, he, sub_self, smul_zero, map_zero]
  rw [hz, map_zero, ← Int.cast_smul_eq_zsmul ℚ] at hs
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  simpa only [inv_smul_smul₀ hn', smul_zero, sub_eq_zero] using
    congrArg (fun z : TensorProduct ℤ ℚ S => (n : ℚ)⁻¹ • z) hs

theorem end_tensor_injective (A : AbelianVariety ℚ) (K : Type) [Field K] [Algebra ℚ K]
    (hsurj : ∀ n : ℕ, 0 < n → Function.Surjective (fun z : A.pointsOver K => n • z)) :
    Function.Injective (rationalTensor (endRing A K)) := by
  intro s t h
  by_contra hne
  apply endRing_tensor_ne_zero A K hsurj (s-t) (sub_ne_zero.mpr hne)
  rw [map_sub, h, sub_self]

end Q484.Rank
