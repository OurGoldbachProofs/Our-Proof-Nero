import Q484.Curve.GaussianFive

namespace Q484.Curve
noncomputable section

/-- A faithful geometric action on the augmentation space, expressed in
the basis 1,i of the elliptic CM field, identifies the rational
endomorphism algebra with the scalar field. -/
theorem trace_endomorphisms_rational {E : Type*} [Ring E] [Nontrivial E] [Algebra ℚ E]
    (r : E →ₗ[ℚ] (Module.End ℚ sumZeroFive × Module.End ℚ sumZeroFive))
    (faithful : Function.Injective r) (unit : r 1 = (1,0))
    (gal : ∀ (e : E) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (x y : sumZeroFive),
      (∀ i, y.val (absoluteFive σ i) = x.val i) → ∀ i,
      (((r e).1 y).val (absoluteFive σ i) : AlgebraicClosure ℚ) +
        ((r e).2 y).val (absoluteFive σ i) * algebraicI =
        σ ((((r e).1 x).val i : AlgebraicClosure ℚ) + ((r e).2 x).val i * algebraicI)) :
    Function.Bijective (algebraMap ℚ E) ∧
      ∀ e : E, e * e = e → e = 0 ∨ e = 1 := by
  have inj := (algebraMap ℚ E).injective
  have sur : Function.Surjective (algebraMap ℚ E) := by
    intro e
    obtain ⟨a,hf,hg⟩ := gaussianFive_scalar (r e).1 (r e).2 (gal e)
    refine ⟨a,faithful ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, map_smul, unit]
    exact Prod.ext hf.symm (by simp [hg])
  refine ⟨⟨inj,sur⟩,?_⟩
  intro e he
  obtain ⟨a,rfl⟩ := sur e
  rw [← map_mul] at he
  have hz : a * (a-1) = 0 := by rw [mul_sub,inj he,mul_one,sub_self]
  rcases mul_eq_zero.mp hz with h | h
  · left
    rw [h,map_zero]
  · right
    rw [sub_eq_zero.mp h,map_one]

end
end Q484.Curve
