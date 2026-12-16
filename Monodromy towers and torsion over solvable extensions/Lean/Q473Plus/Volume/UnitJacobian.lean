import Q473Plus.Volume.LogJacobian

namespace Q473Plus.Volume.Cartier

variable {S : Type} [CommRing S] [Algebra ℂ S] {d : ℕ}

noncomputable def logUnitMatrix (D : Fin d → Derivation ℂ S S)
    (w : Fin d → Fin d → ℕ) (z : Fin d → S) (u : Fin d → Sˣ) :
    Matrix (Fin d) (Fin d) S :=
  Matrix.of fun i j => (w i j : S) + z j * (D j (u i) * (↑((u i)⁻¹) : S))

theorem logUnitMatrix_derivative (D : Fin d → Derivation ℂ S S)
    (w : Fin d → Fin d → ℕ) (z : Fin d → S) (u : Fin d → Sˣ)
    (hz : ∀ j, D j (z j) = 1) (ho : ∀ j k, k ≠ j → D j (z k) = 0)
    (i j : Fin d) :
    z j * D j (toricCoordinates w z (fun k => ↑(u k)) i) =
      logUnitMatrix D w z u i j * toricCoordinates w z (fun k => ↑(u k)) i := by
  have h := log_coordinate_derivative (z j • D j) w z (fun _ => 1) j
    (by change z j * D j (z j) = z j; rw [hz, mul_one])
    (by intro k hk; change z j * D j (z k) = 0; rw [ho j k hk, mul_zero])
    (by intro k; simp) i
  simp only [toricCoordinates, one_mul] at h
  change z j * D j (∏ k, z k ^ w i k) = _ at h
  rw [toricCoordinates, (D j).leibniz]
  simp only [smul_eq_mul, logUnitMatrix, Matrix.of_apply]
  linear_combination (↑(u i) : S) * h -
    (z j * D j (u i) * (∏ k, z k ^ w i k)) * (Units.inv_mul (u i))

theorem logUnitMatrix_isUnit [IsLocalRing S] (D : Fin d → Derivation ℂ S S)
    (w : Fin d → Fin d → ℕ) (z : Fin d → S) (u : Fin d → Sˣ)
    (hz : ∀ j, IsLocalRing.residue S (z j) = 0)
    (hw : (Matrix.of fun i j => (w i j : ℤ)).det ≠ 0) :
    IsUnit (logUnitMatrix D w z u).det := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  rw [RingHom.map_det]
  have he : (logUnitMatrix D w z u).map (IsLocalRing.residue S) =
      (Matrix.of fun i j => (w i j : ℤ)).map
        (fun n => (n : IsLocalRing.ResidueField S)) := by
    ext i j
    simp [logUnitMatrix, hz]
  change ((logUnitMatrix D w z u).map (IsLocalRing.residue S)).det ≠ 0
  rw [he, ← Int.cast_det]
  have hu : IsUnit (((Matrix.of fun i j => (w i j : ℤ)).det) : ℂ) :=
    isUnit_iff_ne_zero.mpr (by exact_mod_cast hw)
  simpa using (hu.map ((IsLocalRing.residue S).comp (algebraMap ℂ S))).ne_zero

end Q473Plus.Volume.Cartier
