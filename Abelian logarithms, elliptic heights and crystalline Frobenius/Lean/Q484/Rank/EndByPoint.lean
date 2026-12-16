import Q484.Rank.EndEvaluation
import Q484.Rank.FaithfulRows

namespace Q484.Rank
open Q484.Geometry
open scoped CategoryTheory.MonObj
attribute [local instance] rationalPointModule geoModule endTensorModule

variable (A : AbelianVariety ℚ) (K : Type) [Field K] [Algebra ℚ K]
    (hfin : ∀ s : endRing A K, s ≠ 0 → Finite s.val.ker)
    (x : A.points) (hx : rationalTensor A.points x ≠ 0)

include hx in
theorem charZero_by_point : CharZero (endRing A K) := by
  constructor
  intro m n h
  have he := congrArg (fun s : endRing A K => rationalTensor A.points (s • x)) h
  simp only [Nat.cast_smul_eq_nsmul, map_nsmul] at he
  rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ n] at he
  have : (m : ℚ) = n := sub_eq_zero.mp ((smul_eq_zero.mp
    (show ((m : ℚ) - n) • rationalTensor A.points x = 0 by rw [sub_smul, he, sub_self])).resolve_right hx)
  exact_mod_cast this

include hx hfin in
theorem domain_by_point (s t : endRing A K) (hs : s ≠ 0) (hst : s * t = 0) : t = 0 := by
  apply endRing_zero_of_evaluation A K hfin x hx t
  by_contra ht
  apply hs
  apply endRing_zero_of_evaluation A K hfin (t • x) ht s
  rw [← mul_smul, hst, zero_smul, map_zero]

include hx hfin in
theorem tensor_injective_by_point : Function.Injective (rationalTensor (endRing A K)) := by
  letI := charZero_by_point A K x hx
  intro s t h
  have hz : rationalTensor (endRing A K) (s - t) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨n, hn, hnz⟩ := (rationalTensor_eq_zero_iff _).mp hz
  rw [zsmul_eq_mul] at hnz
  exact sub_eq_zero.mp (domain_by_point A K hfin x hx n (s - t) (by exact_mod_cast hn) hnz)

theorem rows_by_tensor_injective {ι₁ : Type} [Fintype ι₁] [DecidableEq ι₁]
    (maps : AddSubgroup ((ι₁ → A.pointsOver K) →+ A.pointsOver K))
    (h : ∀ f ∈ maps, ∀ i, rowComponent f i ∈ endRing A K)
    (hi : Function.Injective (rationalTensor (endRing A K))) :
    ∀ f ∈ maps, ∀ i, ∃ d : TensorProduct ℤ ℚ (endRing A K),
      (rowComponent f i ≠ 0 → d ≠ 0) ∧ ∀ z,
        rationalTensor _ (rowComponent f i z) = d • rationalTensor _ z := by
  intro f hf i
  let s : endRing A K := ⟨rowComponent f i, h f hf i⟩
  refine ⟨rationalTensor _ s, fun hn he => ?_, fun z => (endTensor_smul s z).symm⟩
  exact hn (congrArg Subtype.val (hi (he.trans (map_zero _).symm)))

end Q484.Rank

