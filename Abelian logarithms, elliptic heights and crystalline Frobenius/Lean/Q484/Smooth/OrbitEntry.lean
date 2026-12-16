import Q484.Smooth.OrbitProduct

namespace Q484.Smooth

open Q484.Compression

variable {R Λ : Type*} [Fintype R] [DecidableEq R] [DecidableEq Λ] {n : ℕ}

theorem prodOrbit_entry (J : ℕ) (a : R → Λ → (Fin n → ℤ) →+ ℂ)
    (b : R → (Fin n → ℤ) →+ ℂ) (x : Fin n → ℤ)
    (i j : R → Fin J) (l h : R → Λ) :
    prodOrbit J a b x (fun r => (i r, l r)) (fun r => (j r, h r)) =
      if l = h then Complex.exp (∑ r, a r (l r) (-x)) *
        (∏ r, characterShift J (b r (-x)) (i r) (j r)) else 0 := by
  rw [prodOrbit, piMatrix_apply]
  by_cases hl : l = h
  · subst h
    rw [Complex.exp_sum]
    simp [fullAction, Matrix.blockDiagonal, characterAction, Finset.prod_mul_distrib]
  · simp only [hl, ↓reduceIte]
    obtain ⟨r, hr⟩ := not_forall.mp (mt funext hl)
    apply Finset.prod_eq_zero (Finset.mem_univ r)
    simp [fullAction, Matrix.blockDiagonal, hr]

end Q484.Smooth
