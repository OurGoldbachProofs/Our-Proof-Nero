import Q473Plus.Effect.LocalThreshold
namespace Q473Plus.Effect
variable {K R Ω X : Type} [Field K] [CommRing R] [Algebra K R] [Field Ω] [Algebra K Ω]

theorem local_pairing (T : ℕ → Submodule K R) (ev : X → R →ₐ[K] Ω)
    (pair : ∀ x, ∃ f : R, ev x f ≠ 0 ∧ ∃ n m : ℕ, ∃ u v : Fin m → R,
      (∀ i, ∃ b, u i ∈ T b) ∧ ∑ i, u i * v i = f^n) :
    ∀ x, ∃ f : R, ev x f ≠ 0 ∧
      1 ∈ Ideal.span (algebraMap R (Localization.Away f) '' (⋃ b, (T b : Set R))) := by
  intro x
  obtain ⟨f,hf,n,m,u,v,hu,h⟩ := pair x
  refine ⟨f,hf,?_⟩
  let φ := algebraMap R (Localization.Away f)
  let J := Ideal.span (φ '' (⋃ b, (T b : Set R)))
  have mem : φ (f^n) ∈ J := by
    rw [← h,map_sum]
    apply Ideal.sum_mem
    intro i _
    rw [map_mul,mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span
      (Set.mem_image_of_mem _ (Set.mem_iUnion.mpr (hu i))))
  have unit : IsUnit (φ (f^n)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit f).pow _
  change (1 : Localization.Away f) ∈ J
  rw [Ideal.eq_top_of_isUnit_mem J mem unit]
  trivial
end Q473Plus.Effect
