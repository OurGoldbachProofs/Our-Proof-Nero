import Q484.Curve.UnequalColumns

namespace Q484.Curve
open Module

variable {A : Type*} [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A]

noncomputable def blockRegularTrace (A : Type*) [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A] :
    A →ₗ[ℚ] ℚ :=
  (LinearMap.trace ℚ A).comp (Algebra.lsmul ℚ ℚ A : A →ₐ[ℚ] Module.End ℚ A).toLinearMap

theorem blockRegularTrace_invariant (σ : A ≃ₐ[ℚ] A) (x : A) :
    blockRegularTrace A (σ x) = blockRegularTrace A x := by
  let f := (Algebra.lsmul ℚ ℚ A : A →ₐ[ℚ] Module.End ℚ A)
  have he : f (σ x) = σ.toLinearEquiv.conj (f x) := by
    ext y
    change σ x * y = σ (x * σ.symm y)
    rw [map_mul, σ.apply_symm_apply]
  change LinearMap.trace ℚ A (f (σ x)) = LinearMap.trace ℚ A (f x)
  rw [he, LinearMap.trace_conj']

theorem blockRegularTrace_idempotent (e : A) (he : e*e = e) (hne : e ≠ 0) :
    blockRegularTrace A e ≠ 0 := by
  let f := (Algebra.lsmul ℚ ℚ A : A →ₐ[ℚ] Module.End ℚ A) e
  have h : f.rangeRestrict.comp f.range.subtype = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨_,x,rfl⟩
    apply Subtype.ext
    change e * (e*x) = e*x
    rw [← mul_assoc,he]
  haveI : Nontrivial (LinearMap.range f) :=
    ⟨⟨⟨e,1,show e * 1 = e by rw [mul_one]⟩,0,fun eq => hne (congrArg Subtype.val eq)⟩⟩
  change LinearMap.trace ℚ A (f.range.subtype.comp f.rangeRestrict) ≠ 0
  rw [LinearMap.trace_comp_comm', h, LinearMap.trace_id]
  exact_mod_cast (Module.finrank_pos (R := ℚ) (M := LinearMap.range f)).ne'

/-- A stable right ideal in a regular rational algebra with division fixed
ring must vanish if it is proper. Average an idempotent and use regular trace. -/
theorem stable_right_kernel_zero (G : Subgroup (A ≃ₐ[ℚ] A)) [Fintype G]
    (fixed : ∀ z : A, (∀ σ : G, σ.val z = z) → z ≠ 0 → IsUnit z)
    (regular : ∀ x : A, ∃ y : A, x*y*x = x)
    (W : AddSubgroup A) (proper : (1 : A) ∉ W)
    (right : ∀ x ∈ W, ∀ y : A, x*y ∈ W)
    (stable : ∀ σ : G, ∀ x ∈ W, σ.val x ∈ W) (x : A) (hx : x ∈ W) : x = 0 := by
  by_contra hne
  obtain ⟨y,hy⟩ := regular x
  let e := x*y
  have he : e*e = e := by unfold e; rw [← mul_assoc,hy]
  have hen : e ≠ 0 := fun h => hne (hy.symm.trans (by rw [show x*y = 0 from h,zero_mul]))
  let z := ∑ σ : G, σ.val e
  have hz : z ∈ W := W.sum_mem (fun σ _ => stable σ e (right x hx y))
  have hf (τ : G) : τ.val z = z := by
    unfold z
    rw [map_sum]
    exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : G => σ.val e)
  have hn : z ≠ 0 := by
    intro h
    have ht := congrArg (blockRegularTrace A) h
    simp only [z,map_sum,blockRegularTrace_invariant,Finset.sum_const,
      Finset.card_univ,map_zero] at ht
    exact (smul_ne_zero Fintype.card_pos.ne_zero (blockRegularTrace_idempotent e he hen)) ht
  obtain ⟨u,hu⟩ := fixed z hf hn
  apply proper
  simpa [← hu] using right z hz (↑u⁻¹)

end Q484.Curve
