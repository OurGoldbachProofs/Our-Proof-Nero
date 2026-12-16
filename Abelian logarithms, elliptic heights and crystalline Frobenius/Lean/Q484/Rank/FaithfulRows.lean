import Q484.Rank.EndRing
import Q484.Rank.EndTensor
import Q484.Geometry.Row

namespace Q484.Rank
open Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section

variable (A : AbelianVariety ℚ) (K : Type) [Field K] [Algebra ℚ K]

abbrev geoModule : Module (endRing A K) (A.pointsOver K) :=
  Module.compHom _ (endRing A K).subtype

attribute [local instance] geoModule endTensorModule

theorem endRing_tensor_ne_zero
    (hsurj : ∀ n : ℕ, 0 < n → Function.Surjective (fun z : A.pointsOver K => n • z))
    (s : endRing A K) (hs : s ≠ 0) : rationalTensor _ s ≠ 0 := by
  intro hz
  obtain ⟨a, ha, he⟩ := (rationalTensor_eq_zero_iff s).mp hz
  have hn : a.natAbs • s = 0 := by
    rw [← natCast_zsmul, Int.natCast_natAbs]
    rcases le_total 0 a with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_smul, he, neg_zero]
  apply hs
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := hsurj a.natAbs (Int.natAbs_pos.mpr ha) x
  change s.val (a.natAbs • y) = 0
  rw [map_nsmul]
  have hval := congrArg (endRing A K).subtype hn
  rw [map_nsmul, map_zero] at hval
  exact DFunLike.congr_fun hval y

theorem scheme_row_components {ι₁ : Type} [Fintype ι₁] [DecidableEq ι₁]
    (maps : AddSubgroup ((ι₁ → A.pointsOver K) →+ A.pointsOver K))
    (h : ∀ f ∈ maps, ∀ i, rowComponent f i ∈ endRing A K)
    (hsurj : ∀ n : ℕ, 0 < n → Function.Surjective (fun z : A.pointsOver K => n • z)) :
    ∀ f ∈ maps, ∀ i, ∃ d : TensorProduct ℤ ℚ (endRing A K),
      (rowComponent f i ≠ 0 → d ≠ 0) ∧ ∀ z,
        rationalTensor _ (rowComponent f i z) = d • rationalTensor _ z := by
  intro f hf i
  let s : endRing A K := ⟨rowComponent f i, h f hf i⟩
  refine ⟨rationalTensor _ s, fun hn => endRing_tensor_ne_zero A K hsurj s ?_, ?_⟩
  · exact fun he => hn (congrArg Subtype.val he)
  · intro z
    exact (endTensor_smul s z).symm

end
end Q484.Rank

