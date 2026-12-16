import Mathlib

namespace Q484.Crystal

open Matrix MvPolynomial

noncomputable section

/-- Coordinates of the two frames in the readout at lines 3135–3140.
The logarithm and central columns include the factor −1/n₀. -/
inductive Col (ι κ : Type*)
  | scalar
  | log (i : ι) (a : Fin 2)
  | center (j : κ)
  | moving (a b : Fin 2)
  | fixed (a b : Fin 2)

variable (F : Type*) [Field F] {ι κ : Type*}

def movingCols : Matrix (Fin 2) (Fin 2) (MvPolynomial (Col ι κ) F) :=
  Matrix.of fun a b => X (.moving a b)

def fixedCols : Matrix (Fin 2) (Fin 2) (MvPolynomial (Col ι κ) F) :=
  Matrix.of fun a b => X (.fixed a b)

def denominator : MvPolynomial (Col ι κ) F := (fixedCols F).det

def numerator : ((ι × Fin 2) ⊕ κ) ⊕ (Fin 2 × Fin 2) → MvPolynomial (Col ι κ) F
  | .inl (.inl (i, a)) => ((movingCols F).adjugate *ᵥ (fun b => X (.log i b))) a
  | .inl (.inr j) => X .scalar * X (.center j)
  | .inr (a, b) => ((fixedCols F (ι := ι) (κ := κ)).adjugate *
      movingCols F (ι := ι) (κ := κ)) a b

private theorem quadratic_det {σ : Type*} (S : Matrix (Fin 2) (Fin 2) (MvPolynomial σ F))
    (hS : ∀ i j, (S i j).IsHomogeneous 1) : S.det.IsHomogeneous 2 := by
  rw [Matrix.det_fin_two, sub_eq_add_neg]
  exact ((hS 0 0).mul (hS 1 1)).add ((hS 0 1).mul (hS 1 0)).neg

private theorem quadratic_column {σ : Type*} (S : Matrix (Fin 2) (Fin 2) (MvPolynomial σ F))
    (v : Fin 2 → MvPolynomial σ F) (hS : ∀ i j, (S i j).IsHomogeneous 1)
    (hv : ∀ i, (v i).IsHomogeneous 1) (a : Fin 2) :
    ((S.adjugate *ᵥ v) a).IsHomogeneous 2 := by
  rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
  apply quadratic_det
  intro i j
  by_cases h : j = a
  · subst j
    simpa using hv i
  · simpa [Matrix.updateCol_ne h] using hS i j

theorem denominator_homogeneous :
    (denominator F (ι := ι) (κ := κ)).IsHomogeneous 2 :=
  quadratic_det F _ (fun _ _ => isHomogeneous_X _ _)

theorem numerator_homogeneous (t : ((ι × Fin 2) ⊕ κ) ⊕ (Fin 2 × Fin 2)) :
    (numerator F t).IsHomogeneous 2 := by
  rcases t with (⟨i, a⟩ | j) | ⟨a, b⟩
  · exact quadratic_column F (movingCols F) (fun k => X (Col.log (κ := κ) i k))
      (fun _ _ => isHomogeneous_X _ _) (fun _ => isHomogeneous_X _ _) a
  · have h : (X (Col.scalar (ι := ι) (κ := κ)) : MvPolynomial (Col ι κ) F).IsHomogeneous 1 :=
      isHomogeneous_X _ _
    exact h.mul (isHomogeneous_X _ _)
  · exact quadratic_column F (fixedCols F)
      (fun k => movingCols F (ι := ι) (κ := κ) k b)
      (fun _ _ => isHomogeneous_X _ _) (fun _ => isHomogeneous_X _ _) a

end
end Q484.Crystal
