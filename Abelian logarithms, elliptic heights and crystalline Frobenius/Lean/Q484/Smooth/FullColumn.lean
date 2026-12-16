import Q484.Smooth.CharacterAction

namespace Q484.Smooth

variable {R Λ : Type*} [Fintype Λ] [DecidableEq Λ]

noncomputable def fullColumn (J : ℕ) (a : Λ → (R → ℤ) →+ ℂ) (b : (R → ℤ) →+ ℂ)
    (x : R → ℤ) (i : Fin J × Λ) : ℂ :=
  Complex.exp (a i.2 x) * characterJet J (b x) i.1

noncomputable def fullAction (J : ℕ) (a : Λ → (R → ℤ) →+ ℂ) (b : (R → ℤ) →+ ℂ)
    (u : R → ℤ) : Matrix (Fin J × Λ) (Fin J × Λ) ℂ :=
  Matrix.blockDiagonal (fun l => characterAction J (a l (-u), b (-u)))

theorem fullAction_column (J : ℕ) (a : Λ → (R → ℤ) →+ ℂ) (b : (R → ℤ) →+ ℂ)
    (u x : R → ℤ) :
    (fullAction J a b u).mulVec (fullColumn J a b x) = fullColumn J a b (x-u) := by
  funext ⟨i,l⟩
  have he := congrFun (characterShift_phase J (b (-u)) (b x) (a l (-u)) (a l x)) i
  rw [show x - u = -u + x by abel]
  simpa [fullAction, fullColumn, characterAction, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.blockDiagonal, ite_mul, map_add] using he

theorem fullAction_zero (J : ℕ) (a : Λ → (R → ℤ) →+ ℂ) (b : (R → ℤ) →+ ℂ) :
    fullAction J a b 0 = 1 := by
  simp only [fullAction, neg_zero, map_zero]
  change Matrix.blockDiagonal (fun _ : Λ => characterAction J 0) = _
  rw [characterAction_zero]
  exact Matrix.blockDiagonal_one

theorem fullAction_add (J : ℕ) (a : Λ → (R → ℤ) →+ ℂ) (b : (R → ℤ) →+ ℂ)
    (u v : R → ℤ) :
    fullAction J a b (u+v) = fullAction J a b u * fullAction J a b v := by
  unfold fullAction
  rw [← Matrix.blockDiagonal_mul]
  apply congrArg Matrix.blockDiagonal
  funext l
  simp only [neg_add, map_add]
  exact characterAction_add J (a l (-u), b (-u)) (a l (-v), b (-v))

end Q484.Smooth

