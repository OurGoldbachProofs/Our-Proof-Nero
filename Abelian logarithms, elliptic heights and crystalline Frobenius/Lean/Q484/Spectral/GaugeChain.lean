import Q484.Spectral.GaugeMatrix

namespace Q484.Spectral

/- Paper lines 4887–4894. Step k acts from time k to time k+1. -/
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

noncomputable def gaugeProduct (A : ℕ → Matrix ι ι K) : ℕ → Matrix ι ι K
  | 0 => 1
  | n+1 => A n * gaugeProduct A n

theorem gaugeProduct_telescope (A D E : ℕ → Matrix ι ι K)
    (hDE : ∀ k, D k * E k = 1) (hED : ∀ k, E k * D k = 1) (n : ℕ) :
    gaugeProduct (fun k => D (k+1) * A k * E k) n =
      D n * gaugeProduct A n * E 0 := by
  induction n with
  | zero => simp [gaugeProduct, hDE]
  | succ n ih =>
    rw [gaugeProduct, ih, gaugeProduct]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (E n) (D n), hED, Matrix.one_mul]

theorem gaugeProduct_endpoints {α β : Type*} (A D E : ℕ → Matrix ι ι K)
    (hDE : ∀ k, D k * E k = 1) (hED : ∀ k, E k * D k = 1) (n : ℕ)
    (L : Matrix α ι K) (R : Matrix ι β K) :
    L * gaugeProduct (fun k => D (k+1) * A k * E k) n * R =
      (L * D n) * gaugeProduct A n * (E 0 * R) := by
  rw [gaugeProduct_telescope A D E hDE hED]
  simp only [Matrix.mul_assoc]

variable {r B : ℕ}

theorem gaugeWeight_left_inverse (x : K) (hx : x ≠ 0) (j : ℤ) :
    Matrix.diagonal (fun u : Fin r × Fin B => (gaugeWeight x j u)⁻¹) *
      Matrix.diagonal (gaugeWeight x j) = 1 := by
  ext u v
  rw [Matrix.diagonal_mul]
  by_cases h : u = v
  · subst v
    simp [gaugeWeight, zpow_ne_zero _ hx]
  · simp [h]

theorem gaugeChain_corrected {α β : Type*} (x : K) (hx : x ≠ 0)
    (b : ℕ → Matrix (Fin B) (Fin B) K)
    (C : ℕ → Matrix (Fin r × Fin B) (Fin r × Fin B) K)
    (n : ℕ) (L : Matrix α (Fin r × Fin B) K) (R : Matrix (Fin r × Fin B) β K) :
    L * gaugeProduct (fun k => (gaugeMatrix r (b k)).map (Polynomial.eval x) + C k) n * R =
      ((L * Matrix.diagonal (gaugeWeight (r := r) (B := B) x n)) :
        Matrix α (Fin r × Fin B) K) *
        gaugeProduct (fun k =>
          Matrix.kronecker (1 : Matrix (Fin r) (Fin r) K)
            (Matrix.of fun y' y : Fin B =>
              x ^ (((y'.val : ℤ) - y.val)^2 : ℤ) * b k y' y) +
          Matrix.diagonal (fun u => (gaugeWeight x ((k : ℤ)+1) u)⁻¹) *
            C k * Matrix.diagonal (gaugeWeight x k)) n *
      ((Matrix.diagonal (fun u : Fin r × Fin B => (gaugeWeight x 0 u)⁻¹) * R) :
        Matrix (Fin r × Fin B) β K) := by
  let D : ℕ → Matrix (Fin r × Fin B) (Fin r × Fin B) K :=
    fun k => Matrix.diagonal (gaugeWeight x k)
  let E : ℕ → Matrix (Fin r × Fin B) (Fin r × Fin B) K :=
    fun k => Matrix.diagonal (fun u => (gaugeWeight x k u)⁻¹)
  have hDE : ∀ k, D k * E k = 1 := fun k => gaugeWeight_inverse x hx k
  have hED : ∀ k, E k * D k = 1 := fun k => gaugeWeight_left_inverse x hx k
  let A := fun k : ℕ =>
    Matrix.kronecker (1 : Matrix (Fin r) (Fin r) K)
      (Matrix.of fun y' y : Fin B =>
        x ^ (((y'.val : ℤ) - y.val)^2 : ℤ) * b k y' y) + E (k+1) * C k * D k
  have step : (fun k => (gaugeMatrix r (b k)).map (Polynomial.eval x) + C k) =
      (fun k => D (k+1) * A k * E k) := by
    funext k
    dsimp only [A]
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc (D (k+1)) _ (D k),
      ← Matrix.mul_assoc (D (k+1)) (E (k+1)), hDE, Matrix.one_mul,
      Matrix.mul_assoc (C k), hDE, Matrix.mul_one]
    rw [gaugeMatrix_conjugation r (b k) x hx ((k : ℤ)+1), add_sub_cancel_right]
    simp only [D, E, Nat.cast_add, Nat.cast_one]
  rw [step, gaugeProduct_endpoints A D E hDE hED]
  simp only [A, D, E, Nat.cast_add, Nat.cast_one, Nat.cast_zero]

end Q484.Spectral
