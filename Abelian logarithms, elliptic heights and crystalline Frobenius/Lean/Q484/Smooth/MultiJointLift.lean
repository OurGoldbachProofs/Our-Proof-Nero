import Q484.Smooth.JointLift

namespace Q484.Smooth
open scoped Kronecker

def multiJointRows (A R G : Type*) (d J : ℕ) :
    ((A × (R → G)) × (R → JetIndex d J)) ≃ (A × (R → JetIndex d J × G)) where
  toFun p := (p.1.1, fun r => (p.2 r, p.1.2 r))
  invFun p := ((p.1, fun r => (p.2 r).2), fun r => (p.2 r).1)
  left_inv _ := rfl
  right_inv _ := rfl

variable {R G F : Type*} [Fintype R] (A : Type*) [DecidableEq A] {d J : ℕ}

noncomputable def multiJointC (U : R → Matrix (JetIndex d J × G) F ℂ) :=
  ((1 : Matrix A A ℂ) ⊗ₖ jointMatrix U).submatrix (multiJointRows A R G d J) id

noncomputable def multiJointD (D : R → Matrix F (JetIndex d J × G) ℂ) :=
  ((1 : Matrix A A ℂ) ⊗ₖ jointMatrix D).submatrix id (multiJointRows A R G d J)

theorem multiJointColumn (U : R → Matrix (JetIndex d J × G) F ℂ)
    (χ : R → Matrix G F ℂ) (z : R → F → Fin d → ℂ)
    (hu : ∀ r a y f, U r (a,y) f = χ r y f * multiJetColumn J (z r f) a)
    (y : A × (R → G)) (a : R → JetIndex d J) (f : A × (R → F)) :
    multiJointC A U (y,a) f =
      ((1 : Matrix A A ℂ) ⊗ₖ jointMatrix χ) y f *
        tensorJetColumn J (fun r => z r (f.2 r)) a := by
  change (1 : Matrix A A ℂ) y.1 f.1 * (∏ r, U r (a r,y.2 r) (f.2 r)) = _
  simp only [hu, Finset.prod_mul_distrib]
  rw [← mul_assoc]
  rfl

variable [Fintype A] [DecidableEq R] [DecidableEq G] [Fintype G]
    [Fintype F] [DecidableEq F]

theorem multiJointLift (U : R → Matrix (JetIndex d J × G) F ℂ)
    (D : R → Matrix F (JetIndex d J × G) ℂ)
    (hdu : ∀ r, D r * U r = 1) (hud : ∀ r, U r * D r = 1)
    {b c : ℝ} (hu : ∀ r y i, ‖U r y i‖ ≤ b) (hd : ∀ r i y, ‖D r i y‖ ≤ c) :
    multiJointC A U * multiJointD A D = 1 ∧
    multiJointD A D * multiJointC A U = 1 ∧
    (∀ y i, ‖multiJointC A U y i‖ ≤ b ^ Fintype.card R) ∧
    (∀ i y, ‖multiJointD A D i y‖ ≤ c ^ Fintype.card R) := by
  let e := multiJointRows A R G d J
  let P := (1 : Matrix A A ℂ) ⊗ₖ jointMatrix U
  let Q := (1 : Matrix A A ℂ) ⊗ₖ jointMatrix D
  have hp : P * Q = 1 := Compression.kron_retraction _ _ _ _
    (Matrix.one_mul _) (jointMatrix_mul U D hud)
  have hq : Q * P = 1 := Compression.kron_retraction _ _ _ _
    (Matrix.one_mul _) (jointMatrix_mul D U hdu)
  refine ⟨?_, ?_, ?_, ?_⟩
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
  · intro y i
    change ‖(1 : Matrix A A ℂ) (e y).1 i.1 * jointMatrix U (e y).2 i.2‖ ≤ _
    have h := jointMatrix_bound U hu (e y).2 i.2
    rw [Matrix.one_apply]
    split
    · simpa using h
    · rw [zero_mul, norm_zero]
      exact (norm_nonneg _).trans h
  · intro i y
    change ‖(1 : Matrix A A ℂ) i.1 (e y).1 * jointMatrix D i.2 (e y).2‖ ≤ _
    have h := jointMatrix_bound D hd i.2 (e y).2
    rw [Matrix.one_apply]
    split
    · simpa using h
    · rw [zero_mul, norm_zero]
      exact (norm_nonneg _).trans h

end Q484.Smooth

