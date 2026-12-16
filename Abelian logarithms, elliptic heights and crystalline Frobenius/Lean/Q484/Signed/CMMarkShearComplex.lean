import Q484.Signed.CMMarkShearCoordinates
import Q484.HeightGrid.ArchNodes

namespace Q484.Signed
open Q484.Crystal Q484.HeightGrid Q484.Criterion MvPolynomial
variable {F I T : Type} [Field F] [CharZero F] {d L : ℕ}

noncomputable def cmShearComplex (e : Col I T ≃ Fin d) (i j : T → I) (n : ℕ)
    (x : MarkParam I T → Fin L) :=
  cmShearFin e i (n : ℂ) (fun a b => gridNode ℂ (x (.inl (.inl (a,b)))))
    (fun t => gridNode ℂ (x (.inl (.inr t)))) (fun t => gridNode ℂ (x (.inr (j t))))
    (fun t => gridNode ℂ (x (.inl (.inl (j t,0)))))

theorem cm_shear_coordinates_complex (σ : F →ₐ[ℚ] ℂ)
    (e : Col I T ≃ Fin d) (i j : T → I) (n : ℕ) (x : MarkParam I T → Fin L) :
    (fun a => (cmShearCoordinates F e i j n a).map
      (MvPolynomial.map (σ.toRingHom.comp (eval (fun v => gridNode F (x v)))))) =
      cmShearComplex e i j n x := by
  funext a
  unfold cmShearCoordinates cmShearComplex
  rw [cm_shear_fin_map]
  simp only [Function.comp_def, RingHom.comp_apply, eval_X, eval_C, gridNode, map_natCast]

theorem cm_shear_coeff_complex (σ : F →ₐ[ℚ] ℂ)
    (e : Col I T ≃ Fin d) (i j : T → I) (n : ℕ) (x : MarkParam I T → Fin L)
    (t u : Fin d → ℕ) (k : ℕ) :
    σ (eval (fun v => gridNode F (x v)) (cmShearCoeff (cmShearCoordinates F e i j n) t u k)) =
      cmShearEntry (cmShearComplex e i j n x) t u k := by
  rw [← cm_shear_coordinates_complex σ e i j n x]
  exact (cm_shear_entry_map (σ.toRingHom.comp (eval (fun v => gridNode F (x v))))
    (cmShearCoordinates F e i j n) t u k).symm

end Q484.Signed

