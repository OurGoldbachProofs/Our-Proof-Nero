import Mathlib

namespace Q484.Local
open PrimeSpectrum
universe u
variable {K : Type*} [Field K] {A B : Type u} [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B]

/-- Strict transcendence degree drop on a single affine chart forces
a regular equation for the image, without irreducibility of the source. -/
theorem incidenceEquation (φ : A →ₐ[K] B)
    (h : Algebra.trdeg K B < Algebra.trdeg K A) :
    ∃ a : A, a ≠ 0 ∧ φ a = 0 := by
  have hn : ¬ Function.Injective φ :=
    fun hi => (not_le_of_gt h) (trdeg_le_of_injective φ hi)
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨a,b,he,hne⟩ := hn
  exact ⟨a-b, sub_ne_zero.mpr hne, by rw [map_sub,he,sub_self]⟩

/-- A finite affine cover of the incidence source gives a single equation
on the integral affine target. It also cuts out a proper closed set
containing the closure of the union of the chart images. -/
theorem incidenceCoverEquation [IsDomain A] {ι : Type*} [Fintype ι]
    (R : ι → Type u) [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]
    (φ : ∀ i, A →ₐ[K] R i)
    (h : ∀ i, Algebra.trdeg K (R i) < Algebra.trdeg K A) :
    ∃ a : A, a ≠ 0 ∧ (∀ i, φ i a = 0) ∧
      closure (⋃ i, Set.range (PrimeSpectrum.comap (φ i).toRingHom)) ⊆
        zeroLocus ({a} : Set A) ∧ zeroLocus ({a} : Set A) ≠ Set.univ := by
  classical
  choose f hf he using fun i => incidenceEquation (φ i) (h i)
  let a := ∏ i, f i
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hf i
  have hv (i : ι) : φ i a = 0 := by
    unfold a
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (he i)
  refine ⟨a,ha,hv,closure_minimal ?_ (isClosed_zeroLocus _),?_⟩
  · apply Set.iUnion_subset
    intro i
    rintro _ ⟨x,rfl⟩
    rw [mem_zeroLocus,Set.singleton_subset_iff]
    change φ i a ∈ x.asIdeal
    rw [hv]
    exact Ideal.zero_mem _
  · intro hall
    rw [zeroLocus_eq_univ_iff,Set.singleton_subset_iff] at hall
    exact ha (IsReduced.eq_zero _ (show IsNilpotent a from hall))

/-- The same equation vanishes over every extension field on every
point admitting a lift to a member of the source cover. -/
theorem incidencePointEquation {L : Type*} [Field L] [Algebra K L]
    {ι : Type*} {R : ι → Type u} [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]
    (φ : ∀ i, A →ₐ[K] R i) {a : A} (ha : ∀ i, φ i a = 0)
    (x : A →ₐ[K] L) (hx : ∃ i, ∃ y : R i →ₐ[K] L, y.comp (φ i) = x) :
    x a = 0 := by
  obtain ⟨i,y,rfl⟩ := hx
  rw [AlgHom.comp_apply,ha,map_zero]

end Q484.Local

