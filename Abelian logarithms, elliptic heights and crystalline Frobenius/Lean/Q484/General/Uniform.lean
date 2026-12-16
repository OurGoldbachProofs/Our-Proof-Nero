import Q484.General.TensorOrbit
import Q484.General.Pair
import Q484.General.Selected

namespace Q484.General
open MvPolynomial

theorem finite_tensor_orbit {I κ ι : Type} (θ : I → Type) [∀ i, Fintype (θ i)]
    [Fintype κ] [DecidableEq κ] [Fintype ι]
    (k : ℕ) (T : ∀ i, Matrix κ κ (MvPolynomial (θ i) ℚ)) (hT : ∀ i, (T i).det ≠ 0)
    (w : κ → ℂ) (Y : (ι → ℂ) → κ → ℂ) (C : ℝ) (D : ℕ)
    (orbit : ∀ i z, ∃ u : θ i → ℂ,
      Y z = ((T i).map (eval₂Hom (Rat.castHom ℂ) u)).mulVec w ∧ ‖u‖ ≤ C*(1+‖z‖)^D) :
    ∃ (d : I → ℕ) (L : ∀ i, Matrix κ κ (MvPolynomial (θ i) ℤ)),
      (∀ i, 0 < d i) ∧
      (∀ i x y, MvPolynomial.map (Int.castRingHom ℚ) (L i x y) = d i • T i x y) ∧
      (∀ i, (tensorMatrix k (scaledFamily (L i))).det ≠ 0) ∧
      ∀ i z, ∃ u : Option (θ i) → ℂ,
        (fun x : Fin k → κ => ∏ j, Y z (x j)) =
          ((tensorMatrix k (scaledFamily (L i))).map (eval₂Hom (Int.castRingHom ℂ) u)).mulVec
            (fun x => ∏ j, w (x j)) ∧
        ‖u‖ ≤ max C 1 * (1+‖z‖)^D := by
  choose d L hd he hn hu using fun i => tensor_orbit k (T i) (hT i) w Y C D (orbit i)
  refine ⟨d,L,hd,he,hn,?_⟩
  intro i z
  obtain ⟨u,hy,hb⟩ := hu i z
  refine ⟨u,hy,hb.trans (mul_le_mul_of_nonneg_right (max_le_max le_rfl ?_) (by positivity))⟩
  rw [norm_inv, Complex.norm_natCast]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast hd i)

end Q484.General
