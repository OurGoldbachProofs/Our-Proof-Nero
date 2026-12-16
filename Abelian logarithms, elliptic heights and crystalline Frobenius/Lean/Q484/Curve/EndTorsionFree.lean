import Q484.Rank.Tensor

namespace Q484.Curve
open Q484.Rank

theorem endTensorInjective {P : Type*} [AddCommGroup P]
    (R : Subring (AddMonoid.End P))
    (hsurj : ∀ n : ℕ, 0 < n → Function.Surjective (fun x : P => n • x)) :
    Function.Injective (Algebra.TensorProduct.includeRight : R →ₐ[ℤ] TensorProduct ℤ ℚ R) := by
  intro s t h
  change rationalTensor R s = rationalTensor R t at h
  have hz : rationalTensor R (s - t) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨a, ha, he⟩ := (rationalTensor_eq_zero_iff _).mp hz
  have hn : a.natAbs • (s - t) = 0 := by
    rw [← natCast_zsmul, Int.natCast_natAbs]
    rcases le_total 0 a with h' | h'
    · rwa [abs_of_nonneg h']
    · rw [abs_of_nonpos h', neg_smul, he, neg_zero]
  apply sub_eq_zero.mp
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := hsurj a.natAbs (Int.natAbs_pos.mpr ha) x
  change (s - t).val (a.natAbs • y) = 0
  rw [map_nsmul]
  have hval := congrArg R.subtype hn
  rw [map_nsmul, map_zero] at hval
  exact DFunLike.congr_fun hval y

end Q484.Curve
