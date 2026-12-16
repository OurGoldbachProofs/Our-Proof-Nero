import Q484.Readout.TensorShear

namespace Q484.Readout

open Matrix

variable {ι : Type}

theorem coordinateShear_ratCast (u : ι → ℚ) (v : Unit ⊕ ι ⊕ (ι × ι) → ℚ) :
    coordinateShear (fun i => (u i : ℂ)) (fun i => (v i : ℂ)) =
      fun i => (coordinateShear u v i : ℂ) := by
  funext i
  rcases i with (_ | i | ij)
  · rfl
  · change (v (.inr (.inl i)) : ℂ) + (v (.inl ()) : ℂ) * (u i : ℂ) =
      ((v (.inr (.inl i)) + v (.inl ()) * u i : ℚ) : ℂ)
    rw [Rat.cast_add, Rat.cast_mul]
  · rfl

variable [Fintype ι] [DecidableEq ι]

theorem shearMatrix_ratCast (u : ι → ℚ) (x y : Unit ⊕ ι ⊕ (ι × ι)) :
    LinearMap.toMatrix' (coordinateShear (fun i => (u i : ℂ))).toLinearMap x y =
      ((LinearMap.toMatrix' (coordinateShear u).toLinearMap x y : ℚ) : ℂ) := by
  have h : (Pi.single y 1 : Unit ⊕ ι ⊕ (ι × ι) → ℂ) =
      fun i => (((Pi.single y 1 : Unit ⊕ ι ⊕ (ι × ι) → ℚ) i : ℚ) : ℂ) := by
    funext i
    by_cases hi : i = y
    · subst i
      simp
    · simp [Pi.single_eq_of_ne hi]
  change coordinateShear (fun i => (u i : ℂ)) (Pi.single y 1) x =
    ((coordinateShear u (Pi.single y 1) x : ℚ) : ℂ)
  rw [h, coordinateShear_ratCast]

/-- The rational endomorphism on all ordered tensor coordinates in §4. -/
noncomputable def rationalTensorShear (k : ℕ) (u : ι → ℚ) :
    ((Fin k → Unit ⊕ ι ⊕ (ι × ι)) → ℚ) →ₗ[ℚ] ((Fin k → Unit ⊕ ι ⊕ (ι × ι)) → ℚ) :=
  (Matrix.of (fun x y : Fin k → Unit ⊕ ι ⊕ (ι × ι) =>
    ∏ i, LinearMap.toMatrix' (coordinateShear u).toLinearMap (x i) (y i))).mulVecLin

theorem tensorShear_ratCast (k : ℕ) (u : ι → ℚ)
    (v : (Fin k → Unit ⊕ ι ⊕ (ι × ι)) → ℚ) :
    tensorShear k (fun i => (u i : ℂ)) (fun i => (v i : ℂ)) =
      fun i => (rationalTensorShear k u v i : ℂ) := by
  funext x
  change (∑ y : Fin k → Unit ⊕ ι ⊕ (ι × ι),
    (∏ i, LinearMap.toMatrix' (coordinateShear (fun j => (u j : ℂ))).toLinearMap
      (x i) (y i)) * (v y : ℂ)) =
    ((∑ y : Fin k → Unit ⊕ ι ⊕ (ι × ι),
      (∏ i, LinearMap.toMatrix' (coordinateShear u).toLinearMap (x i) (y i)) * v y : ℚ) : ℂ)
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_prod, shearMatrix_ratCast]

end Q484.Readout
