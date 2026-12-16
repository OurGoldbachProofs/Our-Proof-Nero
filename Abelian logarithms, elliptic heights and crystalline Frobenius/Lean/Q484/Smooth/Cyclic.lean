import Q484.Smooth.FourierTest

namespace Q484.Smooth

open Matrix Finset

variable {N : ℕ} [NeZero N]

def cyclicIndex (i : Fin N) (u : ℤ) : Fin N :=
  ⟨(((i.val : ℤ) + u) % (N : ℤ)).toNat, by
    have h : 0 < (N : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have := Int.emod_lt_of_pos ((i.val : ℤ) + u) h
    omega⟩

noncomputable def cyclicShift (N : ℕ) [NeZero N] (u : ℤ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => if cyclicIndex i u = j then 1 else 0

noncomputable def cyclicWave (a : Fin N) (i : Fin N) : ℂ :=
  bitCharacter (i.val : ℤ) ((a.val : ℝ) / N)

theorem cyclicWave_nonzero (a : Fin N) : cyclicWave a ≠ 0 := by
  intro h
  have he := bitCharacter_norm ((0 : Fin N).val : ℤ) ((a.val : ℝ) / N)
  change ‖cyclicWave a 0‖ = 1 at he
  simp [h] at he

theorem cyclicWave_translate (a i : Fin N) (u : ℤ) :
    cyclicWave a (cyclicIndex i u) =
      bitCharacter u ((a.val : ℝ) / N) * cyclicWave a i := by
  have hn : 0 < (N : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have he : ((cyclicIndex i u).val : ℤ) =
      (i.val : ℤ) + u - N * (((i.val : ℤ) + u) / N) := by
    change ((((i.val : ℤ) + u) % (N : ℤ)).toNat : ℤ) = _
    rw [Int.toNat_of_nonneg (Int.emod_nonneg ((i.val : ℤ) + u) hn.ne'), Int.emod_def]
  unfold cyclicWave bitCharacter
  rw [he]
  let q := ((i.val : ℤ) + u) / N
  have hq := Complex.exp_int_mul_two_pi_mul_I (-(q * (a.val : ℤ)))
  rw [← mul_one (Complex.exp _ * Complex.exp _), ← hq,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  change ((2 * (((i.val : ℤ) + u - N * q : ℤ) : ℝ) *
    (Real.pi * ((a.val : ℝ) / N)) : ℝ) : ℂ) * Complex.I = _
  have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  push_cast
  field_simp
  <;> ring

theorem cyclicShift_mulVec (a : Fin N) (u : ℤ) :
    (cyclicShift N u) *ᵥ cyclicWave a =
      bitCharacter u ((a.val : ℝ) / N) • cyclicWave a := by
  funext i
  simp [Matrix.mulVec, dotProduct, cyclicShift, ite_mul, cyclicWave_translate]

theorem cyclicBit_test (n j : ℕ) (b : Bool) (N : ℕ) [NeZero N] :
    ∃ (w : ℕ → ℂ) (u : ℕ → ℤ),
      (∀ k ∈ range (2*n+1), ‖w k‖ ≤ 1 ∧ |u k| ≤ (2 : ℤ)^j * n) ∧
      ∀ a : Fin N, (∑ k ∈ range (2*n+1), w k • (cyclicShift N (u k) *ᵥ cyclicWave a)) =
        (halfConvolution centeredLength (cosineDensity n) b
          (2^j * ((a.val : ℝ) / N)) : ℂ) • cyclicWave a := by
  obtain ⟨w, u, hw, h⟩ := cosineBit_fourier n j b
  refine ⟨w, u, hw, ?_⟩
  intro a
  rw [h, Finset.sum_smul]
  simp only [cyclicShift_mulVec, smul_smul]

theorem cyclicBit_matrix (n j : ℕ) (b : Bool) (N : ℕ) [NeZero N] :
    ∃ (w : ℕ → ℂ) (u : ℕ → ℤ),
      (∀ k ∈ range (2*n+1), ‖w k‖ ≤ 1 ∧ |u k| ≤ (2 : ℤ)^j * n) ∧
      ∀ a : Fin N, (∑ k ∈ range (2*n+1), w k • cyclicShift N (u k)) *ᵥ cyclicWave a =
        (halfConvolution centeredLength (cosineDensity n) b
          (2^j * ((a.val : ℝ) / N)) : ℂ) • cyclicWave a := by
  obtain ⟨w, u, hw, h⟩ := cyclicBit_test n j b N
  refine ⟨w, u, hw, ?_⟩
  intro a
  rw [← h a]
  generalize range (2*n+1) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [sum_insert hk, sum_insert hk, Matrix.add_mulVec, Matrix.smul_mulVec, ih]

end Q484.Smooth
