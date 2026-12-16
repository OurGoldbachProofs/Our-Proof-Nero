import Q484.Crystal.GraphIdentity
import Q484.Crystal.CMWeierstrass

namespace Q484.Crystal
open MvPolynomial

variable {B k : Type*} [CommRing B] [Field k] [DecidableEq k] [IsAlgClosed k] [Infinite k]

omit [IsAlgClosed k] [Infinite k] in
theorem affine_good_domain (E : WeierstrassCurve.Affine k)
    (Q : Bool → MvPolynomial Bool k)
    (nz : ∀ i, ∃ z ∈ affineOpen E, eval (affineCoords E z) (Q i) ≠ 0) :
    {z | ¬ (z ∈ affineOpen E ∧ ∀ i, eval (affineCoords E z) (Q i) ≠ 0)}.Finite := by
  refine plane_cofinite_denominators _ (affineOpen_finite E) _ (affineCoords_inj E)
    _ _ (affineLinear_degree E) (affineCubic_degree E) (affineCoords_curve E) Q ?_
  intro i
  obtain ⟨A,D,he⟩ := plane_normal_form (affineLinear E) (affineCubic E) (Q i)
  refine ⟨A,D,?_,fun z hz => he _ (affineCoords_curve E z hz)⟩
  obtain ⟨z,hz,hn⟩ := nz i
  by_contra! e
  apply hn
  rw [he _ (affineCoords_curve E z hz),e.1,e.2]
  simp

/-- Coordinate identities on a model imply equality everywhere on
the specialized point group, including points over the poles. -/
theorem graph_equality (s : B →+* k) (W : WeierstrassCurve B)
    [(W.map s).toAffine.IsElliptic]
    (a b c d : Bool → MvPolynomial Bool B)
    (eq : ∀ i, planeEquation W ∣ a i*d i - b i*c i)
    (u v : AddMonoid.End (W.map s).toAffine.Point)
    (nb : ∀ i, ∃ z ∈ affineOpen (W.map s).toAffine,
      eval (affineCoords (W.map s).toAffine z) (MvPolynomial.map s (b i)) ≠ 0)
    (nd : ∀ i, ∃ z ∈ affineOpen (W.map s).toAffine,
      eval (affineCoords (W.map s).toAffine z) (MvPolynomial.map s (d i)) ≠ 0)
    (left : ∀ z ∈ affineOpen (W.map s).toAffine, (∀ i,
      eval (affineCoords (W.map s).toAffine z) (MvPolynomial.map s (b i)) ≠ 0) →
      u z ∈ affineOpen (W.map s).toAffine ∧ ∀ i,
      affineCoords (W.map s).toAffine (u z) i =
      eval (affineCoords (W.map s).toAffine z) (MvPolynomial.map s (a i)) /
      eval (affineCoords (W.map s).toAffine z) (MvPolynomial.map s (b i)))
    (right : ∀ z ∈ affineOpen (W.map s).toAffine, (∀ i,
      eval (affineCoords (W.map s).toAffine z) (MvPolynomial.map s (d i)) ≠ 0) →
      v z ∈ affineOpen (W.map s).toAffine ∧ ∀ i,
      affineCoords (W.map s).toAffine (v z) i =
      eval (affineCoords (W.map s).toAffine z) (MvPolynomial.map s (c i)) /
      eval (affineCoords (W.map s).toAffine z) (MvPolynomial.map s (d i))) :
    u = v := by
  let E := (W.map s).toAffine
  let : Infinite E.Point := infinite_affine_points E
  have hb := affine_good_domain E (fun i => MvPolynomial.map s (b i)) nb
  have hd := affine_good_domain E (fun i => MvPolynomial.map s (d i)) nd
  apply addHom_eq_off_finite u v _ (hb.union hd)
  intro z hz
  have h1 : z ∈ affineOpen E ∧ ∀ i, eval (affineCoords E z) (MvPolynomial.map s (b i)) ≠ 0 :=
    not_not.mp (fun hh => hz (Or.inl hh))
  have h2 : z ∈ affineOpen E ∧ ∀ i, eval (affineCoords E z) (MvPolynomial.map s (d i)) ≠ 0 :=
    not_not.mp (fun hh => hz (Or.inr hh))
  obtain ⟨hu,lu⟩ := left z h1.1 h1.2
  obtain ⟨hv,lv⟩ := right z h2.1 h2.2
  apply affineCoords_inj E hu hv
  funext i
  rw [lu i,lv i]
  apply specialize_graph_identity s W _ _ _ _ (eq i) _ _ (h1.2 i) (h2.2 i)
  cases z with
  | zero => exact (h1.1 rfl).elim
  | some x y h => exact h.1

end Q484.Crystal

