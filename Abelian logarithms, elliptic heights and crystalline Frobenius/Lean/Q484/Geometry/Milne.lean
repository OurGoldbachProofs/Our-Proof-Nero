import Q484.Geometry.Isogeny

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Geometry.AbelianVariety

variable {K : Type} [Field K] (A : AbelianVariety K)

/-- The finite flat part of Milne, Abelian Varieties, Theorem 8.2,
for positive integers. No degree or surjectivity input is used. -/
def MilneFiniteFlat : Prop :=
  ∀ n : ℕ, 0 < n → IsFinite (A.multiplication n).left ∧ Flat (A.multiplication n).left

theorem connected_base : ConnectedSpace ↥A.variety.left := by
  have := A.connected
  have hs : Surjective (fieldSpecMap K (AlgebraicClosure K)) := by
    refine (show Flat (fieldSpecMap K (AlgebraicClosure K)) ∧ Surjective (fieldSpecMap K (AlgebraicClosure K)) from ?_).2
    apply (flat_and_surjective_SpecMap_iff
      (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))).mpr
    change (algebraMap K (AlgebraicClosure K)).FaithfullyFlat
    exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  exact (pullback.fst A.variety.hom (fieldSpecMap K (AlgebraicClosure K))).surjective.connectedSpace
    (Scheme.Hom.continuous _)

theorem finite_flat_onto (f : A.variety.left ⟶ A.variety.left)
    [IsFinite f] [Flat f] : Surjective f := by
  have := A.connected_base
  have := LocallyOfFiniteType.isLocallyNoetherian A.variety.hom
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hc : IsClopen (Set.range f) := by
    rw [← Set.image_univ]
    exact ⟨f.isClosedMap _ isClosed_univ, f.isOpenMap _ isOpen_univ⟩
  exact ⟨Set.range_eq_univ.mp (hc.eq_univ (Set.range_nonempty _))⟩

theorem milne_surjective_over (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    (h : A.MilneFiniteFlat) :
    ∀ n : ℕ, 0 < n → Function.Surjective (fun z : A.pointsOver L => n • z) := by
  intro n hn
  obtain ⟨hf, hflat⟩ := h n hn
  have := A.finite_flat_onto (A.multiplication n).left
  exact A.multiplication_surjective_over L n

end Q484.Geometry.AbelianVariety


