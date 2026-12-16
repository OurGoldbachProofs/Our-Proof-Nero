import Q484.Crystal.GraphExtension

namespace Q484.Crystal
open MvPolynomial Filter

variable {k : Type*} [Field k] (W : WeierstrassCurve k)
    (P Q : Bool → MvPolynomial Bool k)

/-- The target equation on the graph, after clearing both denominators. -/
theorem planeCleared_of_onGraph {z y : W.toAffine.Point}
    (h : onGraph W.toAffine P Q z y) :
    eval (affineCoords W.toAffine z)
      (planeCleared W (P false) (Q false) (P true) (Q true)) = 0 := by
  obtain ⟨_, hn, hy, hr⟩ := h
  have he : W.toAffine.Equation (affineCoords W.toAffine y false)
      (affineCoords W.toAffine y true) := by
    cases y with
    | zero => exact (hy rfl).elim
    | some a b hab => exact hab.1
  rw [WeierstrassCurve.Affine.equation_iff, hr false, hr true] at he
  have hb := hn false
  have hd := hn true
  field_simp at he
  simp only [planeCleared, map_sub, map_mul, map_add, map_pow, eval_C]
  linear_combination he

/-- A cofinite graph criterion conditional on defined coordinates suffices.
Each denominator may have a different nonvanishing witness. -/
theorem planeCleared_cofinite
    (nz : ∀ i, ∃ z ∈ affineOpen W.toAffine,
      eval (affineCoords W.toAffine z) (Q i) ≠ 0)
    (graph : ∀ᶠ z in cofinite, z ∈ affineOpen W.toAffine →
      (∀ i, eval (affineCoords W.toAffine z) (Q i) ≠ 0) →
      ∃ y, onGraph W.toAffine P Q z y) :
    ∀ᶠ z in cofinite, eval (affineCoords W.toAffine z)
      (planeCleared W (P false) (Q false) (P true) (Q true)) = 0 := by
  classical
  have good : ∀ᶠ z in cofinite, z ∈ affineOpen W.toAffine ∧
      ∀ i, eval (affineCoords W.toAffine z) (Q i) ≠ 0 :=
    affine_good_domain W.toAffine Q nz
  filter_upwards [good, graph] with z hz hg
  obtain ⟨y, hy⟩ := hg hz.1 hz.2
  exact planeCleared_of_onGraph W P Q hy

end Q484.Crystal

