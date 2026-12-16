import Q484.Crystal.GraphExtension
import Q484.Crystal.AvoidVertical

namespace Q484.Crystal
open MvPolynomial

variable {B k : Type*} [CommRing B] [Field k]

theorem specialize_affine_witness (s : B →+* k) (W : WeierstrassCurve B)
    [(W.map s).toAffine.IsElliptic] (p : Bool → B)
    (hp : W.toAffine.Equation (p false) (p true)) :
    ∃ z ∈ affineOpen (W.map s).toAffine, ∀ F : MvPolynomial Bool B,
      eval (affineCoords (W.map s).toAffine z) (MvPolynomial.map s F) = s (eval p F) := by
  let E := (W.map s).toAffine
  have he : E.Equation (s (p false)) (s (p true)) := by
    rw [WeierstrassCurve.Affine.equation_iff] at hp ⊢
    have h := congrArg s hp
    simp only [map_add, map_mul, map_pow] at h
    exact h
  let z : E.Point := .some _ _ (E.equation_iff_nonsingular.mp he)
  have hz : affineCoords E z = s ∘ p := by funext i; cases i <;> rfl
  refine ⟨z, by simp [z, affineOpen], ?_⟩
  intro F
  change eval (affineCoords E z) _ = _
  rw [hz]
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | mul_X _ i h => simp only [map_mul, map_X, eval_X, Function.comp_apply, h]

theorem point_witness (s : B →+* k) (W : WeierstrassCurve B)
    [(W.map s).toAffine.IsElliptic] (P Q : Bool → MvPolynomial Bool B)
    (p q : Bool → B)
    (hp : W.toAffine.Equation (p false) (p true))
    (hq : W.toAffine.Equation (q false) (q true))
    (dp : ∀ i, IsUnit (eval p (Q i))) (dq : ∀ i, IsUnit (eval q (Q i)))
    (d : IsUnit (eval p (P false) * eval q (Q false) -
      eval q (P false) * eval p (Q false))) :
    (∀ i, ∃ z ∈ affineOpen (W.map s).toAffine,
      eval (affineCoords (W.map s).toAffine z) (MvPolynomial.map s (Q i)) ≠ 0) ∧
    (∃ x ∈ affineOpen (W.map s).toAffine, ∃ y ∈ affineOpen (W.map s).toAffine,
      (∀ i, eval (affineCoords (W.map s).toAffine x) (MvPolynomial.map s (Q i)) ≠ 0) ∧
      (∀ i, eval (affineCoords (W.map s).toAffine y) (MvPolynomial.map s (Q i)) ≠ 0) ∧
      eval (affineCoords (W.map s).toAffine x) (MvPolynomial.map s (P false)) /
        eval (affineCoords (W.map s).toAffine x) (MvPolynomial.map s (Q false)) ≠
      eval (affineCoords (W.map s).toAffine y) (MvPolynomial.map s (P false)) /
        eval (affineCoords (W.map s).toAffine y) (MvPolynomial.map s (Q false))) := by
  obtain ⟨x,hx,ex⟩ := specialize_affine_witness s W p hp
  obtain ⟨y,hy,ey⟩ := specialize_affine_witness s W q hq
  refine ⟨fun i => ⟨x,hx,by rw [ex]; exact ((dp i).map s).ne_zero⟩,
    x,hx,y,hy,?_,?_,?_⟩
  · intro i
    rw [ex]
    exact ((dp i).map s).ne_zero
  · intro i
    rw [ey]
    exact ((dq i).map s).ne_zero
  · rw [ex, ex, ey, ey, ne_eq, div_eq_div_iff ((dp false).map s).ne_zero
      ((dq false).map s).ne_zero]
    have hd := (d.map s).ne_zero
    rw [map_sub, map_mul, map_mul, ne_eq, sub_eq_zero] at hd
    exact hd

end Q484.Crystal
