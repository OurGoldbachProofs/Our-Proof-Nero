import Q484.JointCrystal.CurveClearedInverse

namespace Q484.JointCrystal
open MvPolynomial

variable {I A R K L : Type} [CommRing A] [CommRing R] [Field K] [Field L] [Algebra K L]
    (i : A →+* K) (j : A →+* R) (f : R →+* L)
    (comm : ∀ a, f (j a) = algebraMap K L (i a))

include comm in
theorem curve_graph_cleared (x : I → R) (d : A)
    (P : MvPolynomial I K) (Q : MvPolynomial I A)
    (h : MvPolynomial.map i Q = C (i d) * P) :
    f (eval₂Hom j x Q) = f (j d) * aeval (f ∘ x) P := by
  have e : f.comp (eval₂Hom j x) =
      (aeval (R := K) (f ∘ x)).toRingHom.comp (MvPolynomial.map i) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [comm]
    · intro a
      simp
  have hh := DFunLike.congr_fun e Q
  change f (eval₂Hom j x Q) = aeval (f ∘ x) (MvPolynomial.map i Q) at hh
  rw [hh,h,map_mul,aeval_C,comm]

include comm in
theorem curve_graph_cleared_unit (hf : Function.Injective f) (x : I → R)
    (d : A) (hd : IsUnit (j d))
    (P P' : MvPolynomial I K) (Q Q' : MvPolynomial I A)
    (h : MvPolynomial.map i Q = C (i d) * P)
    (h' : MvPolynomial.map i Q' = C (i d) * P')
    (product : aeval (f ∘ x) P * aeval (f ∘ x) P' = (1 : L)) :
    ∃ u : Rˣ, aeval (f ∘ x) P = f u := by
  have hn : aeval (f ∘ x) P ≠ (0 : L) := left_ne_zero_of_mul_eq_one product
  have hi : aeval (f ∘ x) P' = (aeval (f ∘ x) P : L)⁻¹ :=
    (inv_eq_of_mul_eq_one_right product).symm
  refine curve_unit_of_cleared_inverse f hf _ hn (j d) hd
    ⟨eval₂Hom j x Q,eval₂Hom j x Q',curve_graph_cleared i j f comm x d P Q h,?_⟩
  rw [curve_graph_cleared i j f comm x d P' Q' h',hi]

end Q484.JointCrystal
