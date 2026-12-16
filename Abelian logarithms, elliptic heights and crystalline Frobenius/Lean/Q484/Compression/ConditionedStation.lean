import Q484.Compression.ConditionedFactor
import Q484.Smooth.Station

namespace Q484.Compression
open Q484.Smooth Finset

variable {I F : Type*} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]

/-- The one-coordinate version of conditionedFactor, with the low rank
comparison already transported to the original state space. -/
theorem conditionedStation (n j N : ℕ) [NeZero N] (b : Bool) {δ : ℝ} (hδ : 0 ≤ δ)
    (e : Fin N ↪ F) (A : Matrix I F ℂ) {a d : ℝ}
    (h : ∃ D : Matrix F I ℂ, D * A = 1 ∧ A * D = 1 ∧
      (∀ i k, ‖A i k‖ ≤ a) ∧ ∀ i k, ‖D i k‖ ≤ d) :
    let C : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun t =>
      (correctedHalf centeredLength (cosineDensity n) δ b
        ((2 : ℝ)^j * (t.val / (N : ℝ))) : ℂ))
    ∃ (D : Matrix F I ℂ) (L : Matrix I (Fin N) ℂ) (P : Matrix (Fin N) I ℂ)
      (w : ℕ → ℂ) (u : ℕ → ℤ),
      D * A = 1 ∧ A * D = 1 ∧ L = A.submatrix id e * waveMatrix N ∧
      P = (waveMatrix N)⁻¹ * D.submatrix e id ∧ P * L = 1 ∧
      (∀ i k, ‖L i k‖ ≤ N * a) ∧ (∀ i k, ‖P i k‖ ≤ N * d) ∧
      (∀ k ∈ range (2*n+1), ‖w k‖ ≤ 1 ∧ |u k| ≤ (2 : ℤ)^j * n) ∧
      ((L * C * P - A.submatrix id e *
        (∑ k ∈ range (2*n+1), w k • cyclicShift N (u k)) * D.submatrix e id).rank : ℝ)
        ≤ 8 * δ * N + 4 * (2 : ℝ)^j := by
  intro C
  obtain ⟨D,hDA,hAD,ha,hd⟩ := h
  obtain ⟨w,u,hw,hr⟩ := smoothStation n j N b hδ
  let X := A.submatrix id e
  let Y := D.submatrix e id
  let S := ∑ k ∈ range (2*n+1), w k • cyclicShift N (u k)
  have hi := Matrix.nonsing_inv_mul (waveMatrix N) (isUnit_iff_ne_zero.mpr (waveMatrix_det_ne_zero N))
  have hi' := Matrix.mul_nonsing_inv (waveMatrix N) (isUnit_iff_ne_zero.mpr (waveMatrix_det_ne_zero N))
  refine ⟨D, X * waveMatrix N, (waveMatrix N)⁻¹ * Y, w, u, hDA, hAD, rfl, rfl,
    ?_, ?_, ?_, hw, ?_⟩
  · have hy : Y * X = 1 := conditionedColumns e A D hDA
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y, hy, Matrix.one_mul, hi]
  · intro i k
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _t : Fin N, a := by
        apply Finset.sum_le_sum
        intro t _
        rw [norm_mul, waveMatrix_norm, mul_one]
        exact ha i (e t)
      _ = _ := by simp
  · intro i k
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _t : Fin N, d := by
        apply Finset.sum_le_sum
        intro t _
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (waveMatrix_inv_norm i t)).trans
          (hd (e t) k)
      _ = _ := by simp
  · let E := waveMatrix N * C - S * waveMatrix N
    have he : X * waveMatrix N * C * ((waveMatrix N)⁻¹ * Y) - X * S * Y =
        X * E * ((waveMatrix N)⁻¹ * Y) := by
      unfold E
      rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc X, Matrix.mul_assoc X (S * waveMatrix N), Matrix.mul_assoc S,
        ← Matrix.mul_assoc (waveMatrix N), hi', Matrix.one_mul, Matrix.mul_assoc X S]
    rw [he]
    exact (Nat.cast_le.mpr ((Matrix.rank_mul_le_left (X * E) _).trans
      (Matrix.rank_mul_le_right X E))).trans hr

theorem conditionedStation_fixed (n j N : ℕ) [NeZero N] (b : Bool) {δ : ℝ}
    (hδ : 0 ≤ δ) (e : Fin N ↪ F) (A : Matrix I F ℂ) (D : Matrix F I ℂ)
    {a d : ℝ} (hDA : D * A = 1) (hAD : A * D = 1)
    (ha : ∀ i k, ‖A i k‖ ≤ a) (hd : ∀ i k, ‖D i k‖ ≤ d) :
    let C : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun t =>
      (correctedHalf centeredLength (cosineDensity n) δ b
        ((2 : ℝ)^j * (t.val / (N : ℝ))) : ℂ))
    ∃ (w : ℕ → ℂ) (u : ℕ → ℤ),
      (∀ k ∈ range (2*n+1), ‖w k‖ ≤ 1 ∧ |u k| ≤ (2 : ℤ)^j * n) ∧
      ((A.submatrix id e * waveMatrix N * C * ((waveMatrix N)⁻¹ * D.submatrix e id)
        - A.submatrix id e * (∑ k ∈ range (2*n+1), w k • cyclicShift N (u k)) *
          D.submatrix e id).rank : ℝ) ≤ 8 * δ * N + 4 * (2 : ℝ)^j := by
  intro C
  obtain ⟨D', L, P, w, u, h', _, rfl, rfl, _, _, _, hw, hr⟩ :=
    conditionedStation n j N b hδ e A ⟨D, hDA, hAD, ha, hd⟩
  have eq : D' = D := by
    calc
      D' = D' * (A * D) := by rw [hAD, Matrix.mul_one]
      _ = D := by rw [← Matrix.mul_assoc, h', Matrix.one_mul]
  subst D'
  exact ⟨w, u, hw, hr⟩

theorem conditionedStation_basis (N : ℕ) [NeZero N] (e : Fin N ↪ F)
    (A : Matrix I F ℂ) (D : Matrix F I ℂ) {a d : ℝ}
    (hDA : D * A = 1) (hAD : A * D = 1)
    (ha : ∀ i k, ‖A i k‖ ≤ a) (hd : ∀ i k, ‖D i k‖ ≤ d) :
    ((waveMatrix N)⁻¹ * D.submatrix e id) * (A.submatrix id e * waveMatrix N) = 1 ∧
    (∀ i k, ‖(A.submatrix id e * waveMatrix N) i k‖ ≤ N * a) ∧
    ∀ i k, ‖((waveMatrix N)⁻¹ * D.submatrix e id) i k‖ ≤ N * d := by
  obtain ⟨D', L, P, _, _, h', _, rfl, rfl, hPL, hL, hP, _, _⟩ :=
    conditionedStation 0 0 N false (le_refl (0 : ℝ)) e A ⟨D, hDA, hAD, ha, hd⟩
  have eq : D' = D := by
    calc
      D' = D' * (A * D) := by rw [hAD, Matrix.mul_one]
      _ = D := by rw [← Matrix.mul_assoc, h', Matrix.one_mul]
  subst D'
  exact ⟨hPL, hL, hP⟩

end Q484.Compression
