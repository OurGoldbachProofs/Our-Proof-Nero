import Q484.Crystal.PlaneFinite
import Q484.Crystal.PlaneNormalForm
import Q484.Crystal.AffineChart

namespace Q484.Crystal

open MvPolynomial Filter
variable {k : Type*} [Field k] (E : WeierstrassCurve.Affine k)

theorem affine_polynomial_cofinite (P : MvPolynomial Bool k)
    (x : E.Point) (hx : x ∈ affineOpen E) (hp : eval (affineCoords E x) P ≠ 0) :
    ∀ᶠ z in cofinite, z ∈ affineOpen E ∧ eval (affineCoords E z) P ≠ 0 := by
  obtain ⟨A,B,h⟩ := plane_normal_form (affineLinear E) (affineCubic E) P
  have nz : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! he
    apply hp
    rw [h _ (affineCoords_curve E x hx),he.1,he.2]
    simp
  have fin := plane_finite_bad (affineOpen E) (affineCoords E) (affineCoords_inj E)
    (affineLinear E) (affineCubic E) A B (affineLinear_degree E) (affineCubic_degree E)
    nz (affineCoords_curve E)
  apply ((affineOpen_finite E).union fin).subset
  intro z hz
  by_cases hu : z ∈ affineOpen E
  · right
    refine ⟨hu,?_⟩
    rw [← h _ (affineCoords_curve E z hu)]
    by_contra he
    exact hz ⟨hu,he⟩
  · exact Or.inl hu

private theorem pair_left_eval (P : MvPolynomial (Bool ⊕ Bool) k) (x y : Bool → k) :
    eval x (eval₂Hom C (Sum.elim X (fun i => C (y i))) P) =
      eval (Sum.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a i ha => simp only [map_mul,ha]; cases i <;> simp

private theorem pair_right_eval (P : MvPolynomial (Bool ⊕ Bool) k) (x y : Bool → k) :
    eval y (eval₂Hom C (Sum.elim (fun i => C (x i)) X) P) =
      eval (Sum.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a i ha => simp only [map_mul,ha]; cases i <;> simp

/-- The second exceptional set can depend on the first point. -/
theorem pair_polynomial_cofinite (P : MvPolynomial (Bool ⊕ Bool) k)
    (x y : E.Point) (hx : x ∈ affineOpen E) (hy : y ∈ affineOpen E)
    (hp : eval (Sum.elim (affineCoords E x) (affineCoords E y)) P ≠ 0) :
    ∀ᶠ u in cofinite, u ∈ affineOpen E ∧ ∀ᶠ v in cofinite,
      v ∈ affineOpen E ∧ eval (Sum.elim (affineCoords E u) (affineCoords E v)) P ≠ 0 := by
  rw [← pair_left_eval] at hp
  filter_upwards [affine_polynomial_cofinite E _ x hx hp] with u hu
  obtain ⟨hu,hpu⟩ := hu
  rw [pair_left_eval, ← pair_right_eval] at hpu
  refine ⟨hu, ?_⟩
  filter_upwards [affine_polynomial_cofinite E _ y hy hpu] with v hv
  exact ⟨hv.1, by rw [← pair_right_eval]; exact hv.2⟩

end Q484.Crystal
