import Q473Plus.Effect.SectionThreshold
namespace Q473Plus.Effect
variable {K R Ω X : Type} [Field K] [CommRing R] [Algebra K R] [Field Ω] [Algebra K Ω]

theorem local_generation (T : ℕ → Submodule K R) (ev : X → R →ₐ[K] Ω)
    (charts : ∀ x, ∃ f : R, ev x f ≠ 0 ∧
      1 ∈ Ideal.span (algebraMap R (Localization.Away f) '' (⋃ b, (T b : Set R)))) :
    ∀ x, ∃ b, ∃ s ∈ T b, ev x s ≠ 0 := by
  intro x
  obtain ⟨f,hf,h⟩ := charts x
  let φ : Localization.Away f →+* Ω := IsLocalization.Away.lift f
    (g := (ev x).toRingHom) (isUnit_iff_ne_zero.mpr hf)
  by_contra! bad
  have ker : Ideal.span (algebraMap R (Localization.Away f) '' (⋃ b, (T b : Set R))) ≤
      RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hs
    rw [SetLike.mem_coe,RingHom.mem_ker]
    unfold φ
    rw [IsLocalization.Away.lift_eq]
    exact bad b s hb
  exact one_ne_zero ((map_one φ).symm.trans (RingHom.mem_ker.mp (ker h)))

theorem local_unit_cover (T : ℕ → Submodule K R) (ev : X → R →ₐ[K] Ω)
    (charts : ∀ x, ∃ f : R, ev x f ≠ 0 ∧ ∃ b, ∃ s ∈ T b,
      IsUnit (algebraMap R (Localization.Away f) s)) :
    ∀ x, ∃ f : R, ev x f ≠ 0 ∧
      1 ∈ Ideal.span (algebraMap R (Localization.Away f) '' (⋃ b, (T b : Set R))) := by
  intro x
  obtain ⟨f,hf,b,s,hs,hu⟩ := charts x
  refine ⟨f,hf,?_⟩
  rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span
    (Set.mem_image_of_mem _ (Set.mem_iUnion.mpr ⟨b,hs⟩))) hu]
  trivial
end Q473Plus.Effect
