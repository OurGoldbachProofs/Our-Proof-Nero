import Q484.Crystal.GraphEquality

namespace Q484.Crystal
open MvPolynomial

theorem specialized_partial_map {B k : Type*} [CommRing B] [Field k]
    (s : B →+* k) (W : WeierstrassCurve B) [(W.map s).toAffine.IsElliptic]
    (P Q : Bool → MvPolynomial Bool B)
    (eq : planeEquation W ∣ planeCleared W (P false) (Q false) (P true) (Q true))
    (nz : ∀ i, ∃ z ∈ affineOpen (W.map s).toAffine,
      eval (affineCoords (W.map s).toAffine z) (MvPolynomial.map s (Q i)) ≠ 0) :
    ∃ U : Set (W.map s).toAffine.Point, Uᶜ.Finite ∧
      ∃ F : (W.map s).toAffine.Point → (W.map s).toAffine.Point,
      ∀ x, (x ∈ U ↔ x ∈ affineOpen (W.map s).toAffine ∧
        ∀ i, eval (affineCoords (W.map s).toAffine x) (MvPolynomial.map s (Q i)) ≠ 0) ∧
      (x ∈ U → F x ∈ affineOpen (W.map s).toAffine ∧ ∀ i,
        affineCoords (W.map s).toAffine (F x) i =
          eval (affineCoords (W.map s).toAffine x) (MvPolynomial.map s (P i)) /
          eval (affineCoords (W.map s).toAffine x) (MvPolynomial.map s (Q i))) := by
  classical
  let E := (W.map s).toAffine
  let U := {x | x ∈ affineOpen E ∧
    ∀ i, eval (affineCoords E x) (MvPolynomial.map s (Q i)) ≠ 0}
  let r := fun x i => eval (affineCoords E x) (MvPolynomial.map s (P i)) /
    eval (affineCoords E x) (MvPolynomial.map s (Q i))
  have can (x : E.Point) : ∃ y : E.Point, x ∈ U → y ∈ affineOpen E ∧
      ∀ i, affineCoords E y i = r x i := by
    by_cases hx : x ∈ U
    · have he : E.Equation (affineCoords E x false) (affineCoords E x true) := by
        cases x with
        | zero => exact (hx.1 rfl).elim
        | some a b h => exact h.1
      have hr : E.Equation (r x false) (r x true) := plane_specialize_point s W W
        _ _ _ _ eq (affineCoords E x) he (hx.2 false) (hx.2 true)
      refine ⟨.some _ _ (E.equation_iff_nonsingular.mp hr),fun _ => ⟨(fun h => by cases h),?_⟩⟩
      intro i
      cases i <;> rfl
    · exact ⟨.zero,fun h => (hx h).elim⟩
  choose F hF using can
  exact ⟨U,affine_good_domain E (fun i => MvPolynomial.map s (Q i)) nz,F,
    fun x => ⟨Iff.rfl,hF x⟩⟩

end Q484.Crystal

