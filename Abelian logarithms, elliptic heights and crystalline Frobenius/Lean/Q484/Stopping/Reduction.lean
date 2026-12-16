import Q484.Stopping.Complexify

namespace Q484.Stopping

variable {κ J : Type*} [Fintype κ]

/-- L1245. An integral generating family over the rationals already
detects failure of invariance over the complex numbers. -/
theorem integral_movement_witness (F : Set (κ → ℤ)) (A : Matrix κ κ ℤ)
    (T : (κ → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hT : ∀ v : κ → ℤ, T (fun i => (v i : ℂ)) = fun i => (A.mulVec v i : ℂ))
    (b : J → κ → ℤ)
    (hb : equationSpace ℚ F = Submodule.span ℚ (Set.range fun j => fun i => (b j i : ℚ)))
    (hm : ∃ v ∈ equationSpace ℂ F, T v ∉ equationSpace ℂ F) :
    ∃ j, (∀ f ∈ F, ∑ i, f i * b j i = 0) ∧
      ∃ g ∈ F, ∑ i, g i * A.mulVec (b j) i ≠ 0 := by
  have hsol (j : J) : ∀ f ∈ F, ∑ i, f i * b j i = 0 := by
    have h : (fun i => (b j i : ℚ)) ∈ equationSpace ℚ F := by
      rw [hb]
      exact Submodule.subset_span (Set.mem_range_self j)
    intro f hf
    simpa only [integralForm_int_rat, Int.cast_eq_zero] using
      (equationSpace_iff _ _ _).mp h f hf
  by_contra hn
  let c : (κ → ℚ) →ₗ[ℚ] (κ → ℂ) :=
    { toFun := fun v i => (v i : ℂ)
      map_add' := by intro x y; funext i; simp
      map_smul' := by intro a x; funext i; simp [Rat.smul_def] }
  let U := (equationSpace ℂ F).comap T
  have hr : equationSpace ℚ F ≤ (U.restrictScalars ℚ).comap c := by
    rw [hb]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change T (fun i => ((b j i : ℚ) : ℂ)) ∈ equationSpace ℂ F
    simp only [Rat.cast_intCast]
    rw [hT, equationSpace_iff]
    intro g hg
    rw [integralForm_int_cast, Int.cast_eq_zero]
    by_contra hne
    exact hn ⟨j, hsol j, g, hg, hne⟩
  have hc : equationSpace ℂ F ≤ U := by
    rw [equationSpace_complexify]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact hr hx
  obtain ⟨v, hv, hn'⟩ := hm
  exact hn' (hc hv)

/-- Bounding the scalar obstruction instead of an enlarged minor. -/
theorem movement_scalar_bound (A : Matrix κ κ ℤ) (g v : κ → ℤ)
    (B H M : ℤ) (hg : ∀ i, |g i| ≤ B) (hv : ∀ i, |v i| ≤ H)
    (hA : ∀ i j, |A i j| ≤ M) :
    |∑ i, g i * A.mulVec v i| ≤
      (Fintype.card κ : ℤ) * (B * ((Fintype.card κ : ℤ) * (M * H))) := by
  have hrow (i : κ) : |A.mulVec v i| ≤ (Fintype.card κ : ℤ) * (M * H) := by
    change |∑ j, A i j * v j| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h : ∑ j, |A i j * v j| ≤ ∑ _j : κ, M * H := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hA i j) (hv j) (abs_nonneg _) ((abs_nonneg _).trans (hA i j))
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∑ i, |g i * A.mulVec v i| ≤
      ∑ _i : κ, B * ((Fintype.card κ : ℤ) * (M * H)) := by
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul (hg i) (hrow i) (abs_nonneg _) ((abs_nonneg _).trans (hg i))
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

end Q484.Stopping
