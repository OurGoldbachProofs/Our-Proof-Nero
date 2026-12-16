import Mathlib

namespace Q484.Signed
open PowerSeries

theorem augmentationFiniteImage {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module (PowerSeries R) M] [IsScalarTower R (PowerSeries R) M]
    [Module.Finite (PowerSeries R) M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hs : Function.Surjective f)
    (hz : ∀ m : M, f ((X : PowerSeries R) • m) = 0) : Module.Finite R N := by
  classical
  obtain ⟨s, hs'⟩ := (Module.Finite.fg_top (R := PowerSeries R) (M := M))
  refine ⟨s.image f, top_unique ?_⟩
  intro n hn
  clear hn
  obtain ⟨m, rfl⟩ := hs n
  have hm : m ∈ Submodule.span (PowerSeries R) (s : Set M) := by
    rw [hs']
    exact Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    obtain ⟨b, hb⟩ := X_dvd_iff.mpr (show constantCoeff (a - C (constantCoeff a)) = 0 by simp)
    have he : f (a • x) = constantCoeff a • f x := by
      rw [← map_smul, ← IsScalarTower.algebraMap_smul (PowerSeries R) (constantCoeff a) x]
      change f (a • x) = f (C (constantCoeff a) • x)
      rw [← sub_eq_zero, ← map_sub, ← sub_smul, hb, mul_smul, hz]
    rw [he]
    exact Submodule.smul_mem _ _ hx

theorem augmentationFinite (p : ℕ) [Fact p.Prime] {D : Type*} [AddCommGroup D]
    [Module ℤ_[p] D] [Module (PowerSeries ℤ_[p]) D]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) D] [Module.Finite (PowerSeries ℤ_[p]) D]
    (E : D →ₗ[ℤ_[p]] D) (hE : ∀ x, E x = (X : PowerSeries ℤ_[p]) • x) :
    Module.Finite ℤ_[p] (LinearMap.ker E) ∧ Module.Finite ℤ_[p] (D ⧸ LinearMap.range E) := by
  let F : D →ₗ[PowerSeries ℤ_[p]] D := (X : PowerSeries ℤ_[p]) • LinearMap.id
  let L : F.ker →ₗ[ℤ_[p]] E.ker :=
    (F.ker.subtype.restrictScalars ℤ_[p]).codRestrict E.ker (by
      intro x
      change E x.val = 0
      rw [hE]
      exact x.property)
  constructor
  · apply augmentationFiniteImage L
    · intro x
      have hx : F x.val = 0 := (hE x.val).symm.trans x.property
      exact ⟨⟨x.val, hx⟩, rfl⟩
    · intro x
      apply Subtype.ext
      exact x.property
  · apply augmentationFiniteImage E.range.mkQ E.range.mkQ_surjective
    intro x
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨x, hE x⟩

end Q484.Signed
