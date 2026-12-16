import Q484.Crystal.CurveModel
import Q484.Crystal.CurveWitnessLift
import Q484.Crystal.WitnessModel
import Q484.Crystal.PlaneSpecialize

namespace Q484.Crystal
open MvPolynomial

theorem graph_model (k : Type*) [Field k] {L : Type*} [Field L]
    [Algebra (Polynomial k) L] (W : WeierstrassCurve L) [W.IsElliptic]
    (P Q : Bool → MvPolynomial Bool L) (p q : Bool → L)
    (hp : W.toAffine.Equation (p false) (p true))
    (hq : W.toAffine.Equation (q false) (q true))
    (dp : ∀ i, eval p (Q i) ≠ 0) (dq : ∀ i, eval q (Q i) ≠ 0)
    (d : eval p (P false) * eval q (Q false) - eval q (P false) * eval p (Q false) ≠ 0)
    (eq : planeEquation W ∣ planeCleared W (P false) (Q false) (P true) (Q true)) :
    ∃ B : Subalgebra (Polynomial k) L, Algebra.FiniteType (Polynomial k) B ∧
      ∃ (W' : WeierstrassCurve B) (P' Q' : Bool → MvPolynomial Bool B),
        W'.IsElliptic ∧ W'.map B.val.toRingHom = W ∧
        (∀ i, MvPolynomial.map B.val.toRingHom (P' i) = P i) ∧
        (∀ i, MvPolynomial.map B.val.toRingHom (Q' i) = Q i) ∧
        planeEquation W' ∣ planeCleared W' (P' false) (Q' false) (P' true) (Q' true) ∧
        ∃ p' q' : Bool → B,
          W'.toAffine.Equation (p' false) (p' true) ∧
          W'.toAffine.Equation (q' false) (q' true) ∧
          (∀ i, IsUnit (eval p' (Q' i))) ∧ (∀ i, IsUnit (eval q' (Q' i))) ∧
          IsUnit (eval p' (P' false) * eval q' (Q' false) -
            eval q' (P' false) * eval p' (Q' false)) := by
  classical
  obtain ⟨s,hs⟩ := curveModel k W
  obtain ⟨t,ht⟩ := curve_witness_lift k W P Q p q hp hq dp dq d
  obtain ⟨F,hF⟩ := eq
  let T : Option (Bool × Bool) → MvPolynomial Bool L
    | none => F
    | some (false,i) => P i
    | some (true,i) => Q i
  obtain ⟨B,hB,hmem,U,hU⟩ := witness_model k (s ∪ t) T
  obtain ⟨W',hw,hW⟩ := hs B (fun x hx => hmem x (Finset.mem_union_left _ hx))
  let P' := fun i => U (some (false,i))
  let Q' := fun i => U (some (true,i))
  have hP (i) : MvPolynomial.map B.val.toRingHom (P' i) = P i := hU (some (false,i))
  have hQ (i) : MvPolynomial.map B.val.toRingHom (Q' i) = Q i := hU (some (true,i))
  refine ⟨B,hB,W',P',Q',hw,hW,hP,hQ,⟨U none,?_⟩,
    ht B (fun x hx => hmem x (Finset.mem_union_right _ hx)) W' P' Q' hW hP hQ⟩
  have hin : Function.Injective (MvPolynomial.map B.val.toRingHom :
      MvPolynomial Bool B → MvPolynomial Bool L) := by
    intro a b hab
    ext m
    have hc := congrArg (fun f : MvPolynomial Bool L => f.coeff m) hab
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at hc
    exact hc
  apply hin
  rw [planeCleared_map, map_mul, planeEquation_map, hW, hP, hQ, hP, hQ, hU]
  exact hF

end Q484.Crystal
