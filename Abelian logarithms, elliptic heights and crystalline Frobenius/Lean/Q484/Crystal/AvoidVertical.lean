import Q484.Crystal.PairFinite
import Q484.Crystal.InfPoints

namespace Q484.Crystal
open Filter MvPolynomial

variable {k : Type*} [Field k] (E : WeierstrassCurve.Affine k)

theorem avoid_vertical (P Q : MvPolynomial Bool k)
    (x y : E.Point) (hx : x ∈ affineOpen E) (hy : y ∈ affineOpen E)
    (hq : eval (affineCoords E x) Q ≠ 0) (hr : eval (affineCoords E y) Q ≠ 0)
    (hne : eval (affineCoords E x) P / eval (affineCoords E x) Q ≠
      eval (affineCoords E y) P / eval (affineCoords E y) Q) (a : k) :
    ∀ᶠ z in cofinite, z ∈ affineOpen E ∧
      eval (affineCoords E z) P ≠ a * eval (affineCoords E z) Q := by
  have hex : ∃ w ∈ affineOpen E, eval (affineCoords E w) (P - C a * Q) ≠ 0 := by
    by_contra! h
    have h1 := h x hx
    have h2 := h y hy
    simp only [map_sub, map_mul, eval_C, sub_eq_zero] at h1 h2
    exact hne (((div_eq_iff hq).mpr h1).trans ((div_eq_iff hr).mpr h2).symm)
  obtain ⟨w, hw, hn⟩ := hex
  simpa only [map_sub, map_mul, eval_C, ne_eq, sub_eq_zero] using
    affine_polynomial_cofinite E (P - C a * Q) w hw hn

theorem avoid_vertical_abscissa [IsAlgClosed k] [E.IsElliptic] (a : k) :
    ∀ᶠ z in cofinite, z ∈ affineOpen E ∧ affineCoords E z false ≠ a := by
  obtain ⟨b, hb⟩ := exists_ne a
  obtain ⟨c, hc⟩ := affine_exists_y E b
  have hz : (WeierstrassCurve.Affine.Point.some b c hc) ∈ affineOpen E := by
    simp [affineOpen]
  have hn : eval (affineCoords E (.some b c hc)) (X false - C a) ≠ 0 := by
    rw [map_sub, eval_X, eval_C, ne_eq, sub_eq_zero]
    exact hb
  simpa only [map_sub, eval_X, eval_C, ne_eq, sub_eq_zero] using
    affine_polynomial_cofinite E _ _ hz hn

end Q484.Crystal
