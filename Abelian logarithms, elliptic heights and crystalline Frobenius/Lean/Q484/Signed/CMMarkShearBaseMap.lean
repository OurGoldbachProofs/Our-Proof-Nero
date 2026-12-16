import Q484.Signed.CMMarkShearFin

namespace Q484.Signed
open Q484.Crystal Polynomial

variable {K L I J : Type} [CommRing K] [CommRing L] {d : ℕ}

theorem cm_shear_polynomial_map (σ : K →+* L) (i : J → I) (n : K)
    (l : I → Fin 2 → K) (g χ q : J → K) (u : Col I J) :
    (cmShearPolynomial i n l g χ q u).map (MvPolynomial.map σ) =
      cmShearPolynomial i (σ n) (fun a b => σ (l a b)) (σ ∘ g) (σ ∘ χ) (σ ∘ q) u := by
  cases u <;> simp [cmShearPolynomial, cmTranslationShear, cmCentralShear,
    Polynomial.map_X, Polynomial.map_C, MvPolynomial.map_X, MvPolynomial.map_C]

theorem cm_shear_fin_map (σ : K →+* L) (e : Col I J ≃ Fin d) (i : J → I) (n : K)
    (l : I → Fin 2 → K) (g χ q : J → K) (u : Fin d) :
    (cmShearFin e i n l g χ q u).map (MvPolynomial.map σ) =
      cmShearFin e i (σ n) (fun a b => σ (l a b)) (σ ∘ g) (σ ∘ χ) (σ ∘ q) u := by
  have he : (MvPolynomial.map σ).comp
      (MvPolynomial.rename (R := K) e).toRingHom =
      (MvPolynomial.rename (R := L) e).toRingHom.comp (MvPolynomial.map σ) := by
    ext a <;> simp
  unfold cmShearFin
  rw [← cm_shear_polynomial_map, Polynomial.map_map, Polynomial.map_map, he]

end Q484.Signed
