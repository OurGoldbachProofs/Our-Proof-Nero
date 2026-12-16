import Q473Plus.Volume.Toric

namespace Q473Plus.Volume.Cartier

variable {S : Type} [CommRing S] [Algebra ℂ S] {r d : ℕ}

theorem constant_product_derivative {I : Type} (D : Derivation ℂ S S)
    (f : I → S) (s : Finset I) (h : ∀ i ∈ s, D (f i) = 0) :
    D (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, D.leibniz, h i (Finset.mem_insert_self _ _),
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj)), smul_zero, smul_zero, add_zero]

/-- Euler derivations in the target chart compute the rows of the
logarithmic Jacobian of a monomial map with constant unit factors. -/
theorem log_coordinate_derivative (D : Derivation ℂ S S)
    (w : Fin r → Fin d → ℕ) (z : Fin d → S) (u : Fin r → S)
    (j : Fin d) (hz : D (z j) = z j) (ho : ∀ k, k ≠ j → D (z k) = 0)
    (hu : ∀ i, D (u i) = 0) (i : Fin r) :
    D (toricCoordinates w z u i) = (w i j : S) * toricCoordinates w z u i := by
  have hrest : D (∏ k ∈ Finset.univ.erase j, z k ^ w i k) = 0 := by
    apply constant_product_derivative
    intro k hk
    rw [D.leibniz_pow, ho k (Finset.mem_erase.mp hk).1, smul_zero, smul_zero]
  have hpow (n : ℕ) : D (z j ^ n) = (n : S) * z j ^ n := by
    cases n with
    | zero => simp
    | succ n =>
      rw [D.leibniz_pow, hz, Nat.succ_sub_one, smul_eq_mul, nsmul_eq_mul, pow_succ]
  rw [toric_factor w z u j i, D.leibniz, hpow, D.leibniz, hu i, hrest]
  simp only [smul_eq_mul]
  ring

end Q473Plus.Volume.Cartier
