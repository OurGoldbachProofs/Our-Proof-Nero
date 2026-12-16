import Mathlib

namespace Q484.Local

open AlgebraicGeometry CategoryTheory TrivSqZeroExt

universe u
variable (R : Type u) [CommRing R]

noncomputable def dualZeroSection : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (DualNumber R)) :=
  Spec.map (CommRingCat.ofHom (fstHom R R R).toRingHom)

theorem dualZeroSection_surjective : Function.Surjective (dualZeroSection R) := by
  change Function.Surjective (PrimeSpectrum.comap (fstHom R R R).toRingHom)
  intro p
  refine ⟨PrimeSpectrum.comap (inlHom R R) p, ?_⟩
  apply PrimeSpectrum.ext
  ext z
  change (inl z.fst : DualNumber R) ∈ p.asIdeal ↔ z ∈ p.asIdeal
  have hz : (inr z.snd : DualNumber R) ∈ p.asIdeal := by
    have hmul : (inr z.snd : DualNumber R) * inr z.snd ∈ p.asIdeal := by
      rw [inr_mul_inr]
      exact p.asIdeal.zero_mem
    exact (p.isPrime.mem_or_mem hmul).elim id id
  constructor
  · intro h
    exact z.inl_fst_add_inr_snd_eq ▸ p.asIdeal.add_mem h hz
  · intro h
    have he := p.asIdeal.sub_mem h hz
    rwa [show z - (inr z.snd : DualNumber R) = inl z.fst from
      sub_eq_iff_eq_add.mpr z.inl_fst_add_inr_snd_eq.symm] at he

variable {R} {X : Scheme.{u}}

theorem dual_zero_range (f : Spec (CommRingCat.of (DualNumber R)) ⟶ X) :
    Set.range (dualZeroSection R ≫ f) = Set.range f := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨dualZeroSection R p, rfl⟩
  · rintro ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ := dualZeroSection_surjective R p
    exact ⟨q, rfl⟩

theorem dual_open_range (f : Spec (CommRingCat.of (DualNumber R)) ⟶ X)
    (U : X.Opens) (h : Set.range (dualZeroSection R ≫ f) ⊆ U) :
    Set.range f ⊆ U := by
  rwa [dual_zero_range] at h

end Q484.Local

