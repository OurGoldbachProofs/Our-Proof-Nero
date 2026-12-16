import Q484.Crystal.PDLocGen

namespace Q484.Crystal
open MvPolynomial
section
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

theorem trace_pair_polynomial (S : Bool → A) {x y : A} (hx : S false = x)
    (hy : S true = y) (z : A) (hz : z ∈ Algebra.adjoin R ({x,y} : Set A)) :
    ∃ P : MvPolynomial Bool R, aeval S P = z := by
  have h : Algebra.adjoin R ({x,y} : Set A) ≤
      (aeval S : MvPolynomial Bool R →ₐ[R] A).range := by
    apply Algebra.adjoin_le
    intro t ht
    rcases ht with rfl | ht
    · exact ⟨X false,by change aeval S (X false : MvPolynomial Bool R) = t; rw [aeval_X,hx]⟩
    · obtain rfl : t = y := ht
      exact ⟨X true,by change aeval S (X true : MvPolynomial Bool R) = t; rw [aeval_X,hy]⟩
  exact h hz

end
variable {R : Type*} [CommRing R] (V : WeierstrassCurve.Affine R) (A : Type*) [CommRing A] [Algebra R A]
    [Algebra V.CoordinateRing A] [IsScalarTower R V.CoordinateRing A]

theorem traceLocalizationGen (d : V.CoordinateRing) [IsLocalization.Away d A]
    (S : Bool → A) (hx : S false = pdLocX V A) (hy : S true = pdLocY V A)
    (z : A) : ∃ P Q : MvPolynomial Bool R,
      IsUnit (aeval S Q) ∧ z * aeval S Q = aeval S P := by
  obtain ⟨t,ht,hu,hzt⟩ := pdLocGen V A (Submonoid.powers d) z
  obtain ⟨P,hP⟩ := trace_pair_polynomial S hx hy (z*t) hzt
  obtain ⟨Q,hQ⟩ := trace_pair_polynomial S hx hy t ht
  exact ⟨P,Q,by rw [hQ]; exact hu,by rw [hQ,hP]⟩

end Q484.Crystal



