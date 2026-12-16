import Q484.Signed.CMMarkShearedMVCut
import Q484.HeightGrid.NodesCost

namespace Q484.Signed
open NumberField Q484.HeightGrid

variable {ι A B V : Type} [Fintype ι] [CommRing A] [CommRing B]

noncomputable def cmShearCoeff (Q : ι → Polynomial (MvPolynomial ι A))
    (t u : ι → ℕ) (k : ℕ) : A :=
  ((∏ i, (Q i)^(t i)).coeff k).coeff (Finsupp.equivFunOnFinite.symm u)

theorem cm_shear_coeff_map (f : A →+* B) (Q : ι → Polynomial (MvPolynomial ι A))
    (t u : ι → ℕ) (k : ℕ) :
    cmShearCoeff (fun i => (Q i).map (MvPolynomial.map f)) t u k =
      f (cmShearCoeff Q t u k) := by
  have he : (∏ i, ((Q i).map (MvPolynomial.map f))^(t i)) =
      (∏ i, (Q i)^(t i)).map (MvPolynomial.map f) := by
    simp only [Polynomial.map_prod, Polynomial.map_pow]
  simp only [cmShearCoeff, he, Polynomial.coeff_map, MvPolynomial.coeff_map]

theorem cm_shear_entry_map {K : Type} [NormedField K]
    (f : A →+* K) (Q : ι → Polynomial (MvPolynomial ι A)) (t u : ι → ℕ) (k : ℕ) :
    cmShearEntry (fun i => (Q i).map (MvPolynomial.map f)) t u k =
      f (cmShearCoeff Q t u k) :=
  cm_shear_coeff_map f Q t u k

variable (F : Type) [Field F]

theorem cm_shear_grid_integral (p : MvPolynomial V ℤ) :
    clearsGrid 1 (MvPolynomial.map (algebraMap ℤ F) p) := by
  refine ⟨MvPolynomial.map (algebraMap ℤ (𝓞 F)) p, ?_⟩
  rw [Nat.cast_one, map_one, one_mul, MvPolynomial.map_map,
    ← IsScalarTower.algebraMap_eq ℤ (𝓞 F) F]

theorem cm_shear_coeff_integral (Q : ι → Polynomial (MvPolynomial ι (MvPolynomial V ℤ)))
    (t u : ι → ℕ) (k : ℕ) :
    clearsGrid 1 (cmShearCoeff (fun i =>
      (Q i).map (MvPolynomial.map (MvPolynomial.map (algebraMap ℤ F)))) t u k) := by
  rw [cm_shear_coeff_map]
  exact cm_shear_grid_integral F _

end Q484.Signed
