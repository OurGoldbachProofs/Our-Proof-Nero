import Q484.Compression.DistinguishedLift

namespace Q484.Smooth

open Q484.Compression
open scoped Kronecker

variable {H : ℕ} {X P Y Z : Type*} (e : X ≃ P × Y) (f : Z × P ≃ Fin H)

def passiveEquiv : (X × Z) ≃ Fin H × Y where
  toFun x := (f (x.2, (e x.1).1), (e x.1).2)
  invFun y := (e.symm ((f.symm y.1).2, y.2), (f.symm y.1).1)
  left_inv := by
    rintro ⟨x,z⟩
    simp
  right_inv := by
    rintro ⟨i,y⟩
    simp

theorem passiveLift [DecidableEq P] [DecidableEq Z] (A : Matrix Y Y ℂ) :
    Matrix.blockDiagonal (fun _ : Z => ((1 : Matrix P P ℂ) ⊗ₖ A).submatrix e e) =
      distinguishedLift (passiveEquiv e f) A := by
  ext ⟨x,z⟩ ⟨x',z'⟩
  change (if z = z' then (1 : Matrix P P ℂ) (e x).1 (e x').1 * A (e x).2 (e x').2
          else 0) =
      (1 : Matrix (Fin H) (Fin H) ℂ) (f (z, (e x).1)) (f (z', (e x').1)) *
        A (e x).2 (e x').2
  by_cases hz : z = z'
  · subst z'
    simp [Matrix.one_apply, Equiv.apply_eq_iff_eq]
  · simp [Matrix.one_apply, Equiv.apply_eq_iff_eq, hz]

end Q484.Smooth
