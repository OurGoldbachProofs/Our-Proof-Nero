import Q484.Signed.CMMarkShearMap
import Q484.Signed.CMMarkShearBaseMap
import Q484.HeightGrid.Shear

namespace Q484.Signed
open Q484.Crystal Q484.HeightGrid MvPolynomial

variable {I T : Type} {d : ℕ}

noncomputable def cmShearCoordinates (F : Type) [CommRing F]
    (e : Col I T ≃ Fin d) (i j : T → I) (n : ℕ) :
    Fin d → Polynomial (MvPolynomial (Fin d) (MvPolynomial (MarkParam I T) F)) :=
  cmShearFin e i (C (n : F)) (fun a b => X (.inl (.inl (a,b))))
    (fun t => X (.inl (.inr t))) (fun t => X (.inr (j t)))
    (fun t => X (.inl (.inl (j t,0))))

theorem cm_shear_coordinates_map {A B : Type} [CommRing A] [CommRing B] (σ : A →+* B)
    (e : Col I T ≃ Fin d) (i j : T → I) (n : ℕ) :
    (fun a => (cmShearCoordinates A e i j n a).map (MvPolynomial.map (MvPolynomial.map σ))) =
      cmShearCoordinates B e i j n := by
  funext a
  unfold cmShearCoordinates
  rw [cm_shear_fin_map]
  simp only [Function.comp_def, MvPolynomial.map_X, MvPolynomial.map_C, map_natCast]

theorem cm_shear_coordinates_integral (F : Type) [Field F]
    (e : Col I T ≃ Fin d) (i j : T → I) (n : ℕ) (t u : Fin d → ℕ) (k : ℕ) :
    clearsGrid 1 (cmShearCoeff (cmShearCoordinates F e i j n) t u k) := by
  rw [← cm_shear_coordinates_map (algebraMap ℤ F) e i j n]
  exact cm_shear_coeff_integral F (cmShearCoordinates ℤ e i j n) t u k

end Q484.Signed
