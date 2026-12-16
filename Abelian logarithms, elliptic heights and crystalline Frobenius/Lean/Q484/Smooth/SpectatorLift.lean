import Q484.Smooth.PassiveLift

namespace Q484.Smooth

open scoped Kronecker

variable {X P Y : Type*} (e : X ≃ P × Y) (W : Type*)

/-- The coordinates of passiveEquiv before enumerating the passive factors. -/
def spectatorEquiv : (X × W) ≃ (W × P) × Y where
  toFun x := ((x.2, (e x.1).1), (e x.1).2)
  invFun y := (e.symm (y.1.2, y.2), y.1.1)
  left_inv := by
    rintro ⟨x,w⟩
    simp
  right_inv := by
    rintro ⟨⟨w,p⟩,y⟩
    simp

theorem spectatorEquiv_passive {H : ℕ} (f : W × P ≃ Fin H) :
    (spectatorEquiv e W).trans (Equiv.prodCongr f (Equiv.refl Y)) = passiveEquiv e f :=
  Equiv.ext fun _ => rfl

theorem spectatorLift [DecidableEq P] [DecidableEq W] (A : Matrix Y Y ℂ) :
    Matrix.blockDiagonal (fun _ : W => ((1 : Matrix P P ℂ) ⊗ₖ A).submatrix e e) =
      ((1 : Matrix (W × P) (W × P) ℂ) ⊗ₖ A).submatrix
        (spectatorEquiv e W) (spectatorEquiv e W) := by
  ext ⟨x,w⟩ ⟨x',w'⟩
  change (if w = w' then (1 : Matrix P P ℂ) (e x).1 (e x').1 * A (e x).2 (e x').2
          else 0) =
      (1 : Matrix (W × P) (W × P) ℂ) (w, (e x).1) (w', (e x').1) *
        A (e x).2 (e x').2
  by_cases hw : w = w'
  · subst w'
    simp [Matrix.one_apply]
  · simp [Matrix.one_apply, hw]

end Q484.Smooth
