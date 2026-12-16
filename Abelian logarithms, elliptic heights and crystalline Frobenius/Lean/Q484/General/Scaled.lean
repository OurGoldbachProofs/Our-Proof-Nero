import Q484.General.Clear

namespace Q484.General
open MvPolynomial
variable {θ κ ι : Type} [Fintype κ] [DecidableEq κ]

noncomputable def scaledFamily (L : Matrix κ κ (MvPolynomial θ ℤ)) :
    Matrix κ κ (MvPolynomial (Option θ) ℤ) :=
  (X none : MvPolynomial (Option θ) ℤ) • L.map (rename some)

theorem scaledFamily_det {L : Matrix κ κ (MvPolynomial θ ℤ)} (hL : L.det ≠ 0) :
    (scaledFamily L).det ≠ 0 := by
  rw [scaledFamily, Matrix.det_smul]
  apply mul_ne_zero (pow_ne_zero _ (X_ne_zero _))
  have hi := MvPolynomial.rename_injective (R := ℤ) some (Option.some_injective θ)
  have hn := hi.ne hL
  rw [map_zero] at hn
  change (L.map (rename (R := ℤ) (@some θ)).toRingHom).det ≠ 0
  change (rename (R := ℤ) (@some θ)).toRingHom L.det ≠ 0 at hn
  rw [RingHom.map_det] at hn
  exact hn

theorem scaledFamily_eval {R : Type} [CommRing R] (f : ℤ →+* R)
    (L : Matrix κ κ (MvPolynomial θ ℤ)) (x : Option θ → R) :
    (scaledFamily L).map (eval₂Hom f x) =
      x none • L.map (eval₂Hom f (fun i => x (some i))) := by
  have he (p : MvPolynomial θ ℤ) :
      eval₂Hom f x (rename some p) = eval₂Hom f (fun i => x (some i)) p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, rename_X, hp]; simp
  ext i j
  simp only [scaledFamily, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, he]
  simp

variable [Fintype θ] [Fintype ι]

theorem scaledFamily_orbit {T : Matrix κ κ (MvPolynomial θ ℚ)}
    {L : Matrix κ κ (MvPolynomial θ ℤ)} {d : ℕ} (hd : 0 < d)
    (hL : ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (L i j) = d • T i j)
    (h : κ → ℂ) (Z : (ι → ℂ) → κ → ℂ) (C : ℝ) (D : ℕ)
    (orbit : ∀ z, ∃ u : θ → ℂ,
      Z z = (T.map (eval₂Hom (Rat.castHom ℂ) u)).mulVec h ∧ ‖u‖ ≤ C*(1+‖z‖)^D) :
    ∀ z, ∃ u : Option θ → ℂ,
      Z z = ((scaledFamily L).map (eval₂Hom (Int.castRingHom ℂ) u)).mulVec h ∧
        ‖u‖ ≤ max C ‖(d : ℂ)⁻¹‖ * (1+‖z‖)^D := by
  intro z
  obtain ⟨u, hu, hb⟩ := orbit z
  refine ⟨fun i => Option.elim i (d : ℂ)⁻¹ u, ?_, ?_⟩
  · rw [scaledFamily_eval]
    change Z z = ((d : ℂ)⁻¹ • L.map (eval₂Hom (Int.castRingHom ℂ) u)).mulVec h
    rw [cleared_eval hL, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hd.ne'), hu]
  · have hmax : 0 ≤ max C ‖(d : ℂ)⁻¹‖ := le_max_of_le_right (norm_nonneg _)
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    cases i with
    | none =>
      exact (le_max_right _ _).trans (le_mul_of_one_le_right hmax
        (one_le_pow₀ (by simp)))
    | some i =>
      exact ((norm_le_pi_norm u i).trans hb).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end Q484.General


