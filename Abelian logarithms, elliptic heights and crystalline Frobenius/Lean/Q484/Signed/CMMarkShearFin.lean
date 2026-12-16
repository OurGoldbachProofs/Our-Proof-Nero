import Q484.Signed.CMMarkShearPolynomial

namespace Q484.Signed
open Q484.Crystal Polynomial
noncomputable section

variable {K I J : Type} [CommRing K] {d : ℕ}

def cmShearFin (e : Col I J ≃ Fin d) (i : J → I) (n : K) (l : I → Fin 2 → K)
    (g χ q : J → K) (u : Fin d) : Polynomial (MvPolynomial (Fin d) K) :=
  (cmShearPolynomial i n l g χ q (e.symm u)).map (MvPolynomial.rename e).toRingHom

theorem cm_shear_fin_degree (e : Col I J ≃ Fin d) (i : J → I) (n : K) (l : I → Fin 2 → K)
    (g χ q : J → K) (u : Fin d) :
    (cmShearFin e i n l g χ q u).natDegree ≤ 2 := by
  unfold cmShearFin
  exact Polynomial.natDegree_map_le.trans (cm_shear_polynomial_degree i n l g χ q (e.symm u))

theorem cm_shear_fin_one (e : Col I J ≃ Fin d) (i : J → I) (n : K) (l : I → Fin 2 → K)
    (g χ q : J → K) (u : Fin d) :
    (cmShearFin e i n l g χ q u).eval 1 = MvPolynomial.X u := by
  have h := Polynomial.eval_map_apply (p := cmShearPolynomial i n l g χ q (e.symm u))
    (MvPolynomial.rename e).toRingHom 1
  rw [map_one, cm_shear_polynomial_one] at h
  refine h.trans ?_
  change MvPolynomial.rename e (MvPolynomial.X (e.symm u) : MvPolynomial (Col I J) K) = _
  rw [MvPolynomial.rename_X, e.apply_symm_apply]

end
end Q484.Signed

