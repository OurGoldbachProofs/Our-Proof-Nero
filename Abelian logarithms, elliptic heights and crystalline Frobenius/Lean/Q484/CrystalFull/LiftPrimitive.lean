import Q484.CrystalFull.PrimitiveFour
import Q484.CrystalFull.NormalForm
import Q484.CrystalFull.LiftCrossed
import Q484.Crystal.PlaneNormalForm

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing Filter MvPolynomial

theorem scaled_normal_form {K : Type*} [Field K]
    (B : ValuationSubring K) (E : WeierstrassCurve.Affine K)
    (P : MvPolynomial Bool K) (A C : Polynomial K)
    (form : ∀ x : Bool → K, x true ^ 2 + (affineLinear E).eval (x false) * x true =
      (affineCubic E).eval (x false) → eval x P = A.eval (x false) + C.eval (x false) * x true)
    (a c : Polynomial B) (t : K)
    (ha : a.map B.toSubring.subtype = Polynomial.C t * A)
    (hc : c.map B.toSubring.subtype = Polynomial.C t * C)
    (z : E.Point) (hz : z ∈ affineOpen E) :
    eval (affineCoords E z) (MvPolynomial.map B.toSubring.subtype (planeCode a c)) =
      t * eval (affineCoords E z) P := by
  rw [eval_planeCode,ha,hc,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_C,
    form _ (affineCoords_curve E z hz),mul_add,mul_assoc]

/-- The scaled rational fraction agrees with the generic formula;
at least one of its reduced terms survives on a cofinite set. -/
theorem primitive_coordinate {K : Type*} [Field K]
    (B : ValuationSubring K) (E : WeierstrassCurve.Affine K) [Infinite E.Point]
    (D : WeierstrassCurve.Affine (ResidueField B))
    (P Q : MvPolynomial Bool K) (value : E.Point → K)
    (h : ∀ᶠ z in cofinite, eval (affineCoords E z) Q ≠ 0 ∧
      value z = eval (affineCoords E z) P / eval (affineCoords E z) Q) :
    ∃ p q : MvPolynomial Bool B,
      (∀ᶠ z in cofinite, eval (affineCoords E z) (MvPolynomial.map B.toSubring.subtype q) ≠ 0 ∧
        value z * eval (affineCoords E z) (MvPolynomial.map B.toSubring.subtype q) =
          eval (affineCoords E z) (MvPolynomial.map B.toSubring.subtype p)) ∧
      ((∀ᶠ y in cofinite, eval (affineCoords D y) (MvPolynomial.map (residue B) p) ≠ 0) ∨
       (∀ᶠ y in cofinite, eval (affineCoords D y) (MvPolynomial.map (residue B) q) ≠ 0)) := by
  obtain ⟨A,C,hp⟩ := plane_normal_form (affineLinear E) (affineCubic E) P
  obtain ⟨F,G,hq⟩ := plane_normal_form (affineLinear E) (affineCubic E) Q
  have ho : ∀ᶠ z in cofinite, z ∈ affineOpen E := affineOpen_finite E
  have hn : F ≠ 0 ∨ G ≠ 0 := by
    obtain ⟨z,hz,hv⟩ := (ho.and h).exists
    by_contra! e
    exact hv.1 (by rw [hq _ (affineCoords_curve E z hz),e.1,e.2]; simp)
  obtain ⟨t,a,c,d,e,ht,ha,hc,hd,he,prim⟩ := primitive_four B A C F G hn
  refine ⟨planeCode a c,planeCode d e,?_,?_⟩
  · filter_upwards [ho,h] with z hz hv
    rw [scaled_normal_form B E P A C hp a c t ha hc z hz,
      scaled_normal_form B E Q F G hq d e t hd he z hz]
    refine ⟨mul_ne_zero ht hv.1,?_⟩
    rw [mul_left_comm,(eq_div_iff hv.1).mp hv.2]
  · rcases prim with h₁|h₂|h₃
    · exact Or.inl (planeCode_eventually (residue B) D a c (Or.inl h₁))
    · exact Or.inl (planeCode_eventually (residue B) D a c (Or.inr h₂))
    · exact Or.inr (planeCode_eventually (residue B) D d e h₃)

end Q484.CrystalFull
