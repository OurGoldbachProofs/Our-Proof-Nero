import Q473Plus.Volume.UnitJacobian

namespace Q473Plus.Volume.Cartier

variable {S : Type} [CommRing S] [Algebra ℂ S] {d : ℕ}

theorem unit_canonical_jacobian (D : Fin d → Derivation ℂ S S)
    (w : Fin d → Fin d → ℕ) (z : Fin d → S) (u : Fin d → Sˣ)
    (hz : ∀ j, D j (z j) = 1) (ho : ∀ j k, k ≠ j → D j (z k) = 0) :
    (Matrix.of fun i j => D j (toricCoordinates w z (fun k => ↑(u k)) i)).det *
      (∏ j, z j) =
    (∏ i, toricCoordinates w z (fun k => ↑(u k)) i) * (logUnitMatrix D w z u).det := by
  rw [← Matrix.det_diagonal, ← Matrix.det_diagonal, ← Matrix.det_mul, ← Matrix.det_mul]
  congr 1
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
  exact (mul_comm _ _).trans ((logUnitMatrix_derivative D w z u hz ho i j).trans
    (mul_comm _ _))

theorem unit_log_power [IsLocalRing S] (D : Fin d → Derivation ℂ S S)
    (w : Fin d → Fin d → ℕ) (z : Fin d → S) (u : Fin d → Sˣ)
    (hz : ∀ j, D j (z j) = 1) (ho : ∀ j k, k ≠ j → D j (z k) = 0)
    (hm : ∀ j, IsLocalRing.residue S (z j) = 0)
    (hw : (Matrix.of fun i j => (w i j : ℤ)).det ≠ 0)
    (m : ℕ) :
    ∃ b : Sˣ, (Matrix.of fun i j =>
      D j (toricCoordinates w z (fun k => ↑(u k)) i)).det ^ m * (∏ j, z j) ^ m =
      (∏ i, toricCoordinates w z (fun k => ↑(u k)) i) ^ m * (b : S) ^ m := by
  obtain ⟨b, hb⟩ := logUnitMatrix_isUnit D w z u hm hw
  refine ⟨b, ?_⟩
  rw [hb, ← mul_pow, ← mul_pow, unit_canonical_jacobian D w z u hz ho]

end Q473Plus.Volume.Cartier
