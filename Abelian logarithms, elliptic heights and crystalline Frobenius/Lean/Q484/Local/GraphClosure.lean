import Mathlib

namespace Q484.Local

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
variable {X Y S : Scheme.{u}} {R K : Type u} [CommRing R] [Field K]

theorem graph_chart_closed (f : X ⟶ Y) (g : Y ⟶ S) [IsSeparated g]
    (chart : Spec (CommRingCat.of R) ⟶ pullback (f ≫ g) g) :
    IsClosed (chart ⁻¹' Set.range (pullback.lift (𝟙 X) f (Category.id_comp (f ≫ g)))) :=
  (Scheme.Hom.isClosedEmbedding
    (pullback.lift (𝟙 X) f (Category.id_comp (f ≫ g)))).isClosed_range.preimage chart.continuous

theorem affine_closed_test (Z : Set (PrimeSpectrum R)) (hZ : IsClosed Z)
    (ev : R →+* K) :
    PrimeSpectrum.comap ev (⟨⊥, inferInstance⟩ : PrimeSpectrum K) ∈ Z ↔
      ∀ a ∈ PrimeSpectrum.vanishingIdeal Z, ev a = 0 := by
  have h : PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal Z : Set R) = Z :=
    (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure Z).trans hZ.closure_eq
  conv_lhs => rw [← h]
  rfl

theorem graph_chart_test (f : X ⟶ Y) (g : Y ⟶ S) [IsSeparated g]
    (chart : Spec (CommRingCat.of R) ⟶ pullback (f ≫ g) g) (ev : R →+* K) :
    let graph := Set.range (pullback.lift (𝟙 X) f (Category.id_comp (f ≫ g)))
    chart (PrimeSpectrum.comap ev (⟨⊥, inferInstance⟩ : PrimeSpectrum K)) ∈ graph ↔
      ∀ a ∈ PrimeSpectrum.vanishingIdeal (R := R) (chart ⁻¹' graph), ev a = 0 :=
  affine_closed_test _ (graph_chart_closed f g chart) ev

theorem graph_range_eq {T : Scheme.{u}} [IsReduced T]
    (f : X ⟶ Y) (g : Y ⟶ S) [IsSeparated g]
    (p : T ⟶ pullback (f ≫ g) g)
    (h : Set.range p ⊆ Set.range (pullback.lift (𝟙 X) f (Category.id_comp (f ≫ g)))) :
    p ≫ pullback.fst (f ≫ g) g ≫ f = p ≫ pullback.snd (f ≫ g) g := by
  let i := pullback.lift (𝟙 X) f (Category.id_comp (f ≫ g))
  have hs : AlgebraicGeometry.Surjective (pullback.fst p i) := by
    constructor
    intro t
    obtain ⟨x, hx⟩ := h ⟨t, rfl⟩
    obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := i) t x hx.symm
    exact ⟨z, hz⟩
  have hi := isIso_of_isClosedImmersion_of_surjective (pullback.fst p i)
  rw [← cancel_epi (pullback.fst p i), ← Category.assoc (pullback.fst p i) p,
    pullback.condition, ← Category.assoc (pullback.fst p i) p, pullback.condition]
  simp [i]

theorem graph_field_eq (f : X ⟶ Y) (g : Y ⟶ S) [IsSeparated g]
    (chart : Spec (CommRingCat.of R) ⟶ pullback (f ≫ g) g) (ev : R →+* K)
    (h : ∀ a ∈ PrimeSpectrum.vanishingIdeal (R := R)
       (chart ⁻¹' Set.range (pullback.lift (𝟙 X) f (Category.id_comp (f ≫ g)))), ev a = 0) :
    (Spec.map (CommRingCat.ofHom ev) ≫ chart) ≫ pullback.fst (f ≫ g) g ≫ f =
      (Spec.map (CommRingCat.ofHom ev) ≫ chart) ≫ pullback.snd (f ≫ g) g := by
  apply graph_range_eq
  rintro _ ⟨x, rfl⟩
  have hx : x = (⟨⊥, inferInstance⟩ : PrimeSpectrum K) := Subsingleton.elim _ _
  rw [hx]
  exact (graph_chart_test f g chart ev).mpr h

end Q484.Local
