import Q484.Division.ReceivingRows

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Division
open Q484.Geometry Q484.Readout
noncomputable section

variable {K D L : Type} [Field K] [Field D] [Field L]
    [Algebra K D] [Algebra K L] [CharZero L]
    {A : AbelianVariety K} (E : VectorExtension A)
    {I : Type} {N : ℕ} (label : (I → ZMod N) →+ E.ambientPoints D)
    (σ : D →ₐ[K] L) (y : E.ambientPoints L)

def receivingTranslate (a : I → ZMod N) : A.pointsOver L :=
  E.project (Over.mk (fieldSpecMap K L)) (y + receivingPoints E σ (label a))

theorem receivingTranslate_injective (hi : Function.Injective label) (hn : N ≠ 0) :
    Function.Injective (receivingTranslate E label σ y) := by
  intro a b hab
  apply hi
  apply receivingPoints_injective E σ
  apply Q484.Mixed.vector_project_injective E hn
  · have ht (v : I → ZMod N) : N • receivingPoints E σ (label v) = 0 := by
      rw [← map_nsmul, kummer_label_torsion, map_zero]
    exact (ht a).trans (ht b).symm
  · unfold receivingTranslate at hab
    rw [map_add, map_add] at hab
    exact add_left_cancel hab

open scoped Classical in
def receivingBad [Fintype I] [NeZero N] (B : Finset (A.pointsOver L)) :
    Finset (I → ZMod N) :=
  Finset.univ.filter (fun a => receivingTranslate E label σ y a ∈ B)

theorem mem_receivingBad [Fintype I] [NeZero N] (B : Finset (A.pointsOver L))
    (a : I → ZMod N) :
    a ∈ receivingBad E label σ y B ↔ receivingTranslate E label σ y a ∈ B := by
  classical
  simp only [receivingBad, Finset.mem_filter, Finset.mem_univ, true_and]

theorem receivingBad_card [Fintype I] [NeZero N] (hi : Function.Injective label)
    (B : Finset (A.pointsOver L)) :
    (receivingBad E label σ y B).card ≤ B.card := by
  classical
  exact Finset.card_le_card_of_injOn (receivingTranslate E label σ y)
    (fun a ha => (mem_receivingBad E label σ y B a).mp ha)
    (receivingTranslate_injective E label σ y hi (NeZero.ne N)).injOn

end
end Q484.Division
