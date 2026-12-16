import Q484.Crystal.GraphExtension
import Q484.Crystal.InfPoints

namespace Q484.Crystal
open Filter MvPolynomial

/-- Remove exceptional points by multiplying all four polynomials by
the same product of vertical lines. -/
theorem graph_shrink {k : Type*} [Field k] [IsAlgClosed k] [Infinite k]
    (E : WeierstrassCurve.Affine k) [E.IsElliptic]
    (P Q : Bool → MvPolynomial Bool k) (F : E.Point → E.Point)
    (h : ∀ᶠ z in cofinite, onGraph E P Q z (F z)) :
    ∃ P' Q' : Bool → MvPolynomial Bool k,
      (∀ i, ∃ z ∈ affineOpen E, eval (affineCoords E z) (Q' i) ≠ 0) ∧
      ∀ z ∈ affineOpen E, (∀ i, eval (affineCoords E z) (Q' i) ≠ 0) →
        onGraph E P' Q' z (F z) := by
  classical
  have bad : {z | ¬ onGraph E P Q z (F z)}.Finite := h
  let S := bad.image (fun z => affineCoords E z false)
  let D : MvPolynomial Bool k := ∏ b ∈ S.toFinset, (X false - C b)
  have iffD (z : E.Point) : eval (affineCoords E z) D ≠ 0 ↔
      affineCoords E z false ∉ S.toFinset := by
    simp only [D,map_prod,map_sub,eval_X,eval_C,Finset.prod_ne_zero_iff,sub_ne_zero]
    constructor
    · intro hn hm
      exact hn _ hm rfl
    · intro hn b hb he
      exact hn (he.symm ▸ hb)
  have good (z : E.Point) (hz : eval (affineCoords E z) D ≠ 0) :
      onGraph E P Q z (F z) := by
    by_contra hn
    exact (iffD z).mp hz (S.mem_toFinset.mpr ⟨z,hn,rfl⟩)
  refine ⟨fun i => P i * D,fun i => Q i * D,?_,?_⟩
  · intro i
    obtain ⟨x,hx⟩ := S.exists_notMem
    obtain ⟨y,hy⟩ := affine_exists_y E x
    let z : E.Point := .some x y hy
    have hd : eval (affineCoords E z) D ≠ 0 :=
      (iffD z).mpr (fun he => hx (S.mem_toFinset.mp he))
    have hg := good z hd
    exact ⟨z,hg.1,by rw [map_mul]; exact mul_ne_zero (hg.2.1 i) hd⟩
  · intro z hz hn
    have hd : eval (affineCoords E z) D ≠ 0 := by
      intro he
      exact hn false (by rw [map_mul,he,mul_zero])
    have hg := good z hd
    refine ⟨hz,hn,hg.2.2.1,fun i => ?_⟩
    rw [hg.2.2.2 i,map_mul,map_mul,mul_div_mul_right _ _ hd]

end Q484.Crystal
