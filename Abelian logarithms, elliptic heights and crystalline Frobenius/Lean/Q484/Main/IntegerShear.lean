import Q484.Main.Orbit

namespace Q484.Main
open Matrix Q484.Readout

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def intShearEntry (w : ι → ℤ) (x y : Letter ι) : ℤ :=
  let v : Letter ι → ℤ := Pi.single y 1
  match x with
  | .inl _ => v (.inl ())
  | .inr (.inl i) => v (.inr (.inl i)) + v (.inl ()) * w i
  | .inr (.inr ij) => v (.inr (.inr ij))

def intTensorShear (k : ℕ) (w : ι → ℤ) :
    Matrix (Fin k → Letter ι) (Fin k → Letter ι) ℤ :=
  Matrix.of fun x y => ∏ i, intShearEntry w (x i) (y i)

theorem cast_shear_entry (K : Type) [Field K] (w : ι → ℤ) (x y : Letter ι) :
    (intShearEntry w x y : K) =
    LinearMap.toMatrix' (coordinateShear (fun i => (w i : K))).toLinearMap x y := by
  have h (a : Letter ι) : (((Pi.single y 1 : Letter ι → ℤ) a : ℤ) : K) =
      (Pi.single y 1 : Letter ι → K) a := by
    by_cases ha : a = y
    · subst a; simp
    · simp [Pi.single_eq_of_ne ha]
  change _ = coordinateShear (fun i => (w i : K)) (Pi.single y 1) x
  rcases x with (_ | i | ij)
  · exact h _
  · simp only [intShearEntry, Int.cast_add, Int.cast_mul, h]
    rfl
  · exact h _

theorem cast_tensor_matrix (K : Type) [Field K] (k : ℕ) (w : ι → ℤ) :
    (intTensorShear k w).map (Int.castRingHom K) =
      Matrix.of (fun x y : Fin k → Letter ι =>
        ∏ i, LinearMap.toMatrix' (coordinateShear (fun j => (w j : K))).toLinearMap
          (x i) (y i)) := by
  ext x y
  simp only [Matrix.map_apply, intTensorShear, Matrix.of_apply, Int.coe_castRingHom,
    Int.cast_prod, cast_shear_entry]

theorem intTensorShear_action (k : ℕ) (w : ι → ℤ) (v : (Fin k → Letter ι) → ℤ) :
    tensorShear k (fun i => (w i : ℂ)) (fun i => (v i : ℂ)) =
      fun i => ((intTensorShear k w).mulVec v i : ℂ) := by
  funext x
  change (∑ y : Fin k → Letter ι,
    (∏ i, LinearMap.toMatrix' (coordinateShear (fun j => (w j : ℂ))).toLinearMap
      (x i) (y i)) * (v y : ℂ)) =
    ((∑ y : Fin k → Letter ι,
      (∏ i, intShearEntry w (x i) (y i)) * v y : ℤ) : ℂ)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_prod, cast_shear_entry]

theorem intTensorShear_bound (k : ℕ) (w : ι → ℤ) :
    ∃ M : ℕ, ∀ i j, |intTensorShear k w i j| ≤ (M : ℤ) := by
  let A := intTensorShear k w
  refine ⟨∑ x, ∑ y, (A x y).natAbs, fun i j => ?_⟩
  have h : (A i j).natAbs ≤ ∑ x, ∑ y, (A x y).natAbs := by
    exact (Finset.single_le_sum (f := fun y => (A i y).natAbs) (by intros; omega)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun x => ∑ y, (A x y).natAbs)
        (by intros; omega) (Finset.mem_univ i))
  rw [← Int.natCast_natAbs]
  exact_mod_cast h

end Q484.Main

