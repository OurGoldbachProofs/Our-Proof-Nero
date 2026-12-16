import Q484.General.TensorOrbit

namespace Q484.General
open MvPolynomial
variable {θ κ : Type} [Fintype θ] [Fintype κ] [DecidableEq κ]

theorem integral_action {R : Type} [CommRing R] (k : ℕ)
    (L : Matrix κ κ (MvPolynomial θ ℤ)) (x : Option θ → ℤ)
    (M : Matrix κ κ R) (c : R)
    (hM : (L.map (eval (fun i => x (some i)))).map (Int.castRingHom R) = c • M)
    (v : (Fin k → κ) → R) :
    (((tensorMatrix k (scaledFamily L)).map (eval x)).map (Int.castRingHom R)).mulVec v =
      ((x none : R) * c)^k • (tensorMatrix k M).mulVec v := by
  rw [tensorMatrix_map,tensorMatrix_map]
  have he : ((scaledFamily L).map (eval x)).map (Int.castRingHom R) =
      ((x none : R) * c) • M := by
    have h : (scaledFamily L).map (eval x) =
        x none • L.map (eval (fun i => x (some i))) :=
      scaledFamily_eval (RingHom.id ℤ) L x
    rw [h, ← smul_smul, ← hM]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.coe_castRingHom]
  rw [he,tensorMatrix_smul,Matrix.smul_mulVec]

end Q484.General


