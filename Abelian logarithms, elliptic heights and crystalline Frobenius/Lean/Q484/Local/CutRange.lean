import Mathlib

open AlgebraicGeometry CategoryTheory

namespace Q484.Local

theorem cut_range {E X : Scheme} (j : E ⟶ X) [IsClosedImmersion j]
    (V : X.Opens) (hV : IsAffineOpen V) (a : Γ(X, V))
    (ha : ∀ b : Γ(X, V), j.app V b = 0 ↔ a ∣ b)
    (x : X) (hx : x ∈ V) :
    x ∈ Set.range j ↔ x ∉ X.basicOpen a := by
  have hr : (j.ker.support : Set X) = Set.range j := by
    rw [Scheme.Hom.support_ker, j.isClosedEmbedding.isClosed_range.closure_eq]
  rw [← hr]
  refine (Scheme.IdealSheafData.mem_support_iff_of_mem
    (I := j.ker) (U := ⟨V, hV⟩) hx).trans ?_
  rw [j.ker_apply, Scheme.mem_zeroLocus_iff]
  change (∀ b : Γ(X, V), j.app V b = 0 → x ∉ X.basicOpen b) ↔ _
  constructor
  · exact fun h => h a ((ha a).mpr dvd_rfl)
  · intro h b hb hxb
    obtain ⟨c, rfl⟩ := (ha b).mp hb
    rw [Scheme.basicOpen_mul] at hxb
    exact h hxb.1

end Q484.Local
