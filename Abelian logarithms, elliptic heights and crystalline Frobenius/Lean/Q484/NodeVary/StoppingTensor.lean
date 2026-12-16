import Q484.General.Reflect
import Q484.General.Tests

namespace Q484.NodeVary

open Q484.General MvPolynomial Filter

variable {ι θ α : Type} [Fintype ι] [DecidableEq ι]

/-- §4.2. Clear once on the underlying lattice, before taking tensor powers. -/
theorem stopping_tensor_family (k : ℕ) (T : Matrix ι ι (MvPolynomial θ ℚ))
    (hT : T.det ≠ 0) :
    ∃ (d : ℕ) (L : Matrix ι ι (MvPolynomial θ ℤ)), 0 < d ∧
      (∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (L i j) = d • T i j) ∧
      L.det ≠ 0 ∧ (tensorMatrix k L).det ≠ 0 := by
  obtain ⟨d, L, hd, hL⟩ := clear_matrix T
  have hn := cleared_det_ne_zero hL hd hT
  exact ⟨d, L, hd, hL, hn, tensorMatrix_det_ne_zero k L hn⟩

variable {T : Matrix ι ι (MvPolynomial θ ℚ)}
  {L : Matrix ι ι (MvPolynomial θ ℤ)} {d : ℕ}

/-- The factor removed is the constant d^k, even at singular parameters. -/
theorem stopping_tensor_invariance (k : ℕ) (hd : 0 < d)
    (hL : ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (L i j) = d • T i j)
    (W : Submodule ℂ ((Fin k → ι) → ℂ))
    (stable : ∀ v ∈ W, ∀ x : θ → ℂ,
      ((tensorMatrix k L).map (eval₂Hom (Int.castRingHom ℂ) x)).mulVec v ∈ W) :
    ∀ v ∈ W, ∀ x : θ → ℂ,
      (tensorMatrix k (T.map (eval₂Hom (Rat.castHom ℂ) x))).mulVec v ∈ W := by
  intro v hv x
  have h := stable v hv x
  rw [tensorMatrix_map, cleared_eval hL, tensorMatrix_smul, Matrix.smul_mulVec] at h
  have hn : (d : ℂ) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne')
  simpa only [inv_smul_smul₀ hn] using W.smul_mem ((d : ℂ) ^ k)⁻¹ h

/-- §4.2, forcing the orbit. The test parameter is fixed before the filter
limit. The resulting stage works simultaneously for all complex parameters. -/
theorem eventual_stopping_tensor_invariance [Finite θ] (k : ℕ) (hd : 0 < d)
    (hL : ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (L i j) = d • T i j)
    (hT : T.det ≠ 0) (l : Filter α) (W : α → Submodule ℂ ((Fin k → ι) → ℂ))
    (tests : ∀ b : θ → ℤ, (L.map (eval b)).det ≠ 0 →
      ∀ᶠ n in l, ∀ v ∈ W n,
        (tensorMatrix k ((L.map (eval b)).map (Int.castRingHom ℂ))).mulVec v ∈ W n) :
    ∀ᶠ n in l, ∀ v ∈ W n, ∀ x : θ → ℂ,
      (tensorMatrix k (T.map (eval₂Hom (Rat.castHom ℂ) x))).mulVec v ∈ W n := by
  cases k with
  | zero =>
    apply Filter.Eventually.of_forall
    intro n v hv x
    have he (A : Matrix ι ι ℂ) : tensorMatrix 0 A = 1 := by
      refine Eq.trans ?_ (tensorMatrix_one (ι := ι) (R := ℂ) 0)
      ext i j
      simp [tensorMatrix]
    rwa [he, Matrix.one_mulVec]
  | succ k =>
    have hn := tensorMatrix_det_ne_zero (k+1) L (cleared_det_ne_zero hL hd hT)
    refine (eventual_matrix_invariance _ hn l W ?_).mono fun n h =>
      stopping_tensor_invariance (k+1) hd hL (W n) h
    intro b hb
    rw [tensorMatrix_map] at hb
    simp only [tensorMatrix_map]
    exact tests b (tensor_det_reflect k _ hb)

end Q484.NodeVary
