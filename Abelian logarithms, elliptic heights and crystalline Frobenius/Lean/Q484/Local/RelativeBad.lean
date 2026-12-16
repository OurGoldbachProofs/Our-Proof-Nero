import Q484.Division.ReceivingBad

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Readout
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

variable {K D L : Type} [Field K] [Field D] [Field L]
    [Algebra K D] [Algebra K L] [CharZero L]
    {A : AbelianVariety K} (E : VectorExtension A)
    {I : Type} {N : ℕ} (label : (I → ZMod N) →+ E.ambientPoints D)
    (σ : D →ₐ[K] L) (y : E.ambientPoints L)

theorem receiving_translate_torsion
    (hy : N • E.project (Over.mk (fieldSpecMap K L)) y = 0) (a : I → ZMod N) :
    N • receivingTranslate E label σ y a = 0 := by
  unfold receivingTranslate
  rw [map_add, smul_add, hy, zero_add, ← map_nsmul, ← map_nsmul,
    kummer_label_torsion, map_zero, map_zero]

variable [Fintype I] [NeZero N]
    (U : A.variety.left.Opens) (B : Finset (A.pointsOver L))

theorem receiving_bad_iff
    (hy : N • E.project (Over.mk (fieldSpecMap K L)) y = 0)
    (hB : ∀ x : A.pointsOver L, N • x = 0 →
      (x ∈ B ↔ x.toMul.left (⊥ : PrimeSpectrum L) ∉ U)) (a : I → ZMod N) :
    a ∈ receivingBad E label σ y B ↔
      (receivingTranslate E label σ y a).toMul.left (⊥ : PrimeSpectrum L) ∉ U :=
  (mem_receivingBad E label σ y B a).trans
    (hB _ (receiving_translate_torsion E label σ y hy a))

/-- An upper cover B is sufficient. Only its restriction to the actual
N-torsion needs to contain every point outside the chosen chart. -/
theorem receiving_bad_cover {g C : ℕ} (hi : Function.Injective label)
    (hy : N • E.project (Over.mk (fieldSpecMap K L)) y = 0)
    (hB : ∀ x : A.pointsOver L, N • x = 0 →
      x.toMul.left (⊥ : PrimeSpectrum L) ∉ U → x ∈ B)
    (hb : B.card ≤ C * N^(2*(g-1))) :
    (∀ a, a ∉ receivingBad E label σ y B →
      (receivingTranslate E label σ y a).toMul.left (⊥ : PrimeSpectrum L) ∈ U) ∧
    (receivingBad E label σ y B).card ≤ C * N^(2*(g-1)) ∧
    (Finset.univ.filter fun a => (receivingTranslate E label σ y a).toMul.left
      (⊥ : PrimeSpectrum L) ∉ U).card ≤ C * N^(2*(g-1)) := by
  have sub (a : I → ZMod N) (h : (receivingTranslate E label σ y a).toMul.left
      (⊥ : PrimeSpectrum L) ∉ U) : a ∈ receivingBad E label σ y B :=
    (mem_receivingBad E label σ y B a).mpr
      (hB _ (receiving_translate_torsion E label σ y hy a) h)
  have hcount := (receivingBad_card E label σ y hi B).trans hb
  exact ⟨fun a ha => Classical.byContradiction fun h => ha (sub a h), hcount,
    (Finset.card_le_card (fun a ha => sub a (Finset.mem_filter.mp ha).2)).trans hcount⟩

end Q484.Local
