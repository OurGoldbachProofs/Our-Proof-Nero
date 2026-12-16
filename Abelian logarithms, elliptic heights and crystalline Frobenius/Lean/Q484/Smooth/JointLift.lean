import Q484.Smooth.JointCharacter
import Q484.Compression.KronBasis

namespace Q484.Smooth
open scoped Kronecker

def jointLiftRows (A R G : Type*) (m : ℕ) :
    ((A × (R → G)) × (R → JetIndex 1 m)) ≃ (A × (R → Fin m × G)) :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl A) (jointJetRows R G m))

variable {R G F : Type*} [Fintype R] [Group G] (A : Type*) [DecidableEq A]

noncomputable def jointLiftC (χ : R → F → G →* ℂˣ) (x : R → F → ℂ) (m : ℕ) :=
  ((1 : Matrix A A ℂ) ⊗ₖ jointMatrix (fun r => sampleForward (χ r) (x r) m)).submatrix
    (jointLiftRows A R G m) id

noncomputable def jointLiftD {m : ℕ} (D : R → Matrix F (Fin m × G) ℂ) :=
  ((1 : Matrix A A ℂ) ⊗ₖ jointMatrix D).submatrix id (jointLiftRows A R G m)

theorem jointLiftColumn (χ : R → F → G →* ℂˣ) (x : R → F → ℂ) (m : ℕ)
    (y : A × (R → G)) (a : R → JetIndex 1 m) (f : A × (R → F)) :
    jointLiftC A χ x m (y,a) f =
      ((1 : Matrix A A ℂ) ⊗ₖ jointCharacter χ) y f *
        tensorJetColumn m (fun r (_ : Fin 1) => x r (f.2 r)) a := by
  change (1 : Matrix A A ℂ) y.1 f.1 * jointJetMatrix χ x m (y.2,a) f.2 = _
  rw [jointCharacterColumn, Matrix.kronecker_apply, mul_assoc]

variable [Fintype A] [DecidableEq R] [DecidableEq G] [Fintype G]
    [Fintype F] [DecidableEq F]

theorem jointLift {m : ℕ} (χ : R → F → G →* ℂˣ) (x : R → F → ℂ)
    (D : R → Matrix F (Fin m × G) ℂ)
    (hda : ∀ r, D r * sampleForward (χ r) (x r) m = 1)
    (had : ∀ r, sampleForward (χ r) (x r) m * D r = 1) :
    jointLiftC A χ x m * jointLiftD A D = 1 ∧
    jointLiftD A D * jointLiftC A χ x m = 1 := by
  let U := fun r => sampleForward (χ r) (x r) m
  let e := jointLiftRows A R G m
  let P := (1 : Matrix A A ℂ) ⊗ₖ jointMatrix U
  let Q := (1 : Matrix A A ℂ) ⊗ₖ jointMatrix D
  have hp : P * Q = 1 := Compression.kron_retraction _ _ _ _
    (Matrix.one_mul _) (jointMatrix_mul U D had)
  have hq : Q * P = 1 := Compression.kron_retraction _ _ _ _
    (Matrix.one_mul _) (jointMatrix_mul D U hda)
  constructor
  · ext i j : 1
    change (P * Q) (e i) (e j) = _
    rw [hp, Matrix.one_apply, Matrix.one_apply]
    simp only [e.injective.eq_iff]
  · ext i j : 1
    calc
      _ = (Q * P) i j := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        exact Equiv.sum_comp e (fun y => Q i y * P y j)
      _ = _ := by rw [hq]

end Q484.Smooth
