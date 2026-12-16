import Q484.Crystal.Quaternion

namespace Q484.Crystal

variable {F K ι : Type*} [Field F] [Field K] [Algebra F K]

private theorem separating_coordinate (F : Type*) [Field F] [Algebra F K]
    (x : K) (hx : x ≠ 0) : ∃ f : K →ₗ[F] F, f x ≠ 0 := by
  let b := Module.Free.chooseBasis F K
  by_contra! h
  apply hx
  apply b.repr.injective
  rw [map_zero]
  ext i
  exact h (b.coord i)

private theorem project_intertwiner (f : K →ₗ[F] F)
    (A B : Matrix (Fin 2) (Fin 2) F) (X : Matrix (Fin 2) (Fin 2) K)
    (h : X * A.map (algebraMap F K) = B.map (algebraMap F K) * X) :
    (X.map f).map (algebraMap F K) * A.map (algebraMap F K) =
      B.map (algebraMap F K) * (X.map f).map (algebraMap F K) := by
  have left (x : K) (a : F) : f (x * algebraMap F K a) = f x * a := by
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have right (a : F) (x : K) : f (algebraMap F K a * x) = a * f x := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  ext i j
  have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => f (M i j)) h
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, left, right] at e
  simpa only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul] using
    congrArg (algebraMap F K) e

-- The comparison in the quaternion theorem descends entrywise to a
-- quadratic extension of the field of the two matrix systems.
theorem quaternion_intertwiner_descent
    (A B : ι → Matrix (Fin 2) (Fin 2) F)
    (hA : Submodule.span K (Set.range (fun i => (A i).map (algebraMap F K))) = ⊤)
    (X : Matrix (Fin 2) (Fin 2) K) (dX : X.det = 1)
    (hx : ∀ i, X * (A i).map (algebraMap F K) = (B i).map (algebraMap F K) * X) :
    ∀ i j, IsAlgebraic F (X i j) := by
  have nz : ∃ i j, X i j ≠ 0 := by
    by_contra! h
    have e : X = 0 := by ext i j; exact h i j
    simp [e] at dX
  obtain ⟨u, v, huv⟩ := nz
  obtain ⟨f, hf⟩ := separating_coordinate F (X u v) huv
  obtain ⟨c, hc⟩ := quaternion_intertwiner_scalar
    (fun i => (A i).map (algebraMap F K)) (fun i => (B i).map (algebraMap F K))
    hA ((X.map f).map (algebraMap F K)) X (by rw [dX]; exact isUnit_one)
    (fun i => project_intertwiner f (A i) (B i) X (hx i)) hx
  have entry (i j : Fin 2) : algebraMap F K (f (X i j)) = c * X i j := by
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M i j) hc
  have cn : c ≠ 0 := by
    intro e
    apply hf
    apply (algebraMap F K).injective
    rw [entry, e, zero_mul, map_zero]
  have ds : algebraMap F K (X.map f).det = c ^ 2 := by
    have eq := congrArg Matrix.det hc
    rw [Matrix.det_smul, Fintype.card_fin, dX, mul_one] at eq
    simpa only [Matrix.det_fin_two, Matrix.map_apply, map_sub, map_mul] using eq
  intro i j
  let a := f (X i j) ^ 2 / (X.map f).det
  have ea : algebraMap F K a = X i j ^ 2 := by
    unfold a
    rw [map_div₀, map_pow, entry, ds, mul_pow, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2 cn)]
  refine ⟨Polynomial.X ^ 2 - Polynomial.C a, ?_, ?_⟩
  · intro e
    have h := congrArg (fun p : Polynomial F => p.coeff 2) e
    simp [Polynomial.coeff_X_pow] at h
  · simp [ea]

end Q484.Crystal
