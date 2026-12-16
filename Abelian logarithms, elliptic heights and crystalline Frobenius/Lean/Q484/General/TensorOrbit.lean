import Q484.General.Scaled
import Q484.General.Tensor

namespace Q484.General
open MvPolynomial
variable {θ κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype θ] [Fintype ι]

theorem tensor_orbit (k : ℕ) (T : Matrix κ κ (MvPolynomial θ ℚ)) (hT : T.det ≠ 0)
    (w : κ → ℂ) (Y : (ι → ℂ) → κ → ℂ) (C : ℝ) (D : ℕ)
    (orbit : ∀ z, ∃ u : θ → ℂ,
      Y z = (T.map (eval₂Hom (Rat.castHom ℂ) u)).mulVec w ∧ ‖u‖ ≤ C*(1+‖z‖)^D) :
    ∃ (d : ℕ) (L : Matrix κ κ (MvPolynomial θ ℤ)), 0 < d ∧
      (∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (L i j) = d • T i j) ∧
      (tensorMatrix k (scaledFamily L)).det ≠ 0 ∧
      ∀ z, ∃ u : Option θ → ℂ,
        (fun x : Fin k → κ => ∏ i, Y z (x i)) =
          ((tensorMatrix k (scaledFamily L)).map (eval₂Hom (Int.castRingHom ℂ) u)).mulVec
            (fun x => ∏ i, w (x i)) ∧
        ‖u‖ ≤ max C ‖(d : ℂ)⁻¹‖ * (1+‖z‖)^D := by
  obtain ⟨d,L,hd,hL⟩ := clear_matrix T
  refine ⟨d,L,hd,hL,tensorMatrix_det_ne_zero k _
    (scaledFamily_det (cleared_det_ne_zero hL hd hT)),?_⟩
  intro z
  obtain ⟨u,hu,hb⟩ := scaledFamily_orbit hd hL w Y C D orbit z
  refine ⟨u,?_,hb⟩
  rw [tensorMatrix_map,tensorMatrix_pure,hu]

theorem tensor_integral_eval (k : ℕ) (L : Matrix κ κ (MvPolynomial θ ℤ))
    (x : Option θ → ℤ) :
    (tensorMatrix k (scaledFamily L)).map (eval x) =
      (x none)^k • tensorMatrix k (L.map (eval (fun i => x (some i)))) := by
  rw [tensorMatrix_map]
  have he : (scaledFamily L).map (eval x) =
      x none • L.map (eval (fun i => x (some i))) := by
    exact scaledFamily_eval (RingHom.id ℤ) L x
  rw [he,tensorMatrix_smul]

end Q484.General

