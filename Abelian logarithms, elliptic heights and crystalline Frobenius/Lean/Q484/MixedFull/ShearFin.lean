import Q484.Main.IntegerShear
import Q484.General.Clear

namespace Q484.Mixed
open Q484.Main Q484.Readout MvPolynomial
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} (e : Fin d ≃ Letter ι)

def shearFinEntry (x y : Letter ι) : MvPolynomial ι ℚ :=
  match x with
  | .inr (.inl i) => C ((Pi.single y 1 : Letter ι → ℚ) (.inr (.inl i))) +
      C ((Pi.single y 1 : Letter ι → ℚ) (.inl ())) * X i
  | z => C ((Pi.single y 1 : Letter ι → ℚ) z)

def shearFin : Matrix (Fin d) (Fin d) (MvPolynomial ι ℚ) :=
  (Matrix.of (shearFinEntry (ι := ι))).submatrix e e

theorem shearFin_eval (u : ι → ℂ) :
    (shearFin e).map (eval₂Hom (Rat.castHom ℂ) u) =
    (LinearMap.toMatrix' (coordinateShear u).toLinearMap).submatrix e e := by
  ext a b
  change eval₂Hom (Rat.castHom ℂ) u (shearFinEntry (e a) (e b)) =
    coordinateShear u (Pi.single (e b) 1) (e a)
  generalize e a = x
  generalize e b = y
  rcases x with (_ | i | ij)
  · change _ = (Pi.single y 1 : Letter ι → ℂ) (.inl ())
    simp only [shearFinEntry, Pi.single_apply]
    split_ifs <;> simp
  · change _ = (Pi.single y 1 : Letter ι → ℂ) (.inr (.inl i)) +
      (Pi.single y 1 : Letter ι → ℂ) (.inl ()) * u i
    simp only [shearFinEntry, Pi.single_apply]
    split_ifs <;> simp
  · change _ = (Pi.single y 1 : Letter ι → ℂ) (.inr (.inr ij))
    simp only [shearFinEntry, Pi.single_apply]
    split_ifs <;> simp

theorem shearFin_mulVec (u : ι → ℂ) (v : Letter ι → ℂ) :
    ((shearFin e).map (eval₂Hom (Rat.castHom ℂ) u)).mulVec (v ∘ e) =
      coordinateShear u v ∘ e := by
  rw [shearFin_eval]
  funext i
  let A := LinearMap.toMatrix' (coordinateShear u).toLinearMap
  have h : A.mulVec v = coordinateShear u v := by
    unfold A
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  rw [← h]
  exact Fintype.sum_equiv e (fun j => A (e i) (e j) * v (e j))
    (fun j => A (e i) j * v j) (fun _ => rfl)

theorem shearFin_det : (shearFin e).det ≠ 0 := by
  let f := eval₂Hom (Rat.castHom ℂ) (0 : ι → ℂ)
  have hzero (v : Letter ι → ℂ) : coordinateShear 0 v = v := by
    funext i
    rcases i with (_ | i | ij)
    · rfl
    · change v (.inr (.inl i)) + v (.inl ()) * 0 = _
      simp
    · rfl
  have h : (shearFin e).map f = 1 := by
    unfold f
    rw [shearFin_eval]
    ext i j
    change coordinateShear 0 (Pi.single (e j) 1) (e i) = _
    rw [hzero, Pi.single_apply, Matrix.one_apply]
    simp
  intro hz
  have hd := congrArg f hz
  rw [RingHom.map_det, map_zero] at hd
  change ((shearFin e).map f).det = 0 at hd
  rw [h, Matrix.det_one] at hd
  exact one_ne_zero hd

private theorem castEvalFin (w : ι → ℤ) (p : MvPolynomial ι ℤ) :
    eval₂Hom (Int.castRingHom ℂ) (fun i => (w i : ℂ)) p =
      Int.castRingHom ℂ (eval w p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, eval₂Hom_X', eval_X, Int.coe_castRingHom]

theorem shearFin_mod {den : ℕ} {L : Matrix (Fin d) (Fin d) (MvPolynomial ι ℤ)}
    (hclear : ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (L i j) = den • shearFin e i j)
    (w : ι → ℤ) (ℓ : ℕ) [Fact ℓ.Prime] :
    (L.map (eval w)).map (Int.castRingHom (ZMod ℓ)) =
      (den : ZMod ℓ) • (LinearMap.toMatrix'
        (coordinateShear (fun i => (w i : ZMod ℓ))).toLinearMap).submatrix e e := by
  have h := Q484.General.cleared_eval hclear (fun i => (w i : ℂ))
  rw [shearFin_eval] at h
  ext i j
  have he := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) h
  simp only [Matrix.map_apply, castEvalFin, Int.coe_castRingHom, Matrix.smul_apply,
    smul_eq_mul, Matrix.submatrix_apply, ← cast_shear_entry] at he
  have hi : eval w (L i j) = (den : ℤ) * intShearEntry w (e i) (e j) := by
    exact_mod_cast he
  simp only [Matrix.map_apply, Int.coe_castRingHom, hi, Int.cast_mul, Int.cast_natCast,
    cast_shear_entry, Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply]

end
end Q484.Mixed
