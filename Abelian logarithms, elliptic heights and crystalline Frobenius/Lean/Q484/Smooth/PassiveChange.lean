import Q484.Compression.DistinguishedLift
import Q484.Compression.KronBasis

namespace Q484.Smooth
open Q484.Compression
open scoped Kronecker

variable {H : ℕ} {I Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype Y] [DecidableEq Y] (e : I ≃ Fin H × Y)
    (U V : Matrix (Fin H) (Fin H) ℂ)

noncomputable def passiveChange : Matrix I I ℂ :=
  (U ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix e e

private theorem passive_reindex_mul (P Q : Matrix (Fin H × Y) (Fin H × Y) ℂ) :
    P.submatrix e e * Q.submatrix e e = (P * Q).submatrix e e := by
  ext i j
  exact Fintype.sum_equiv e (fun k => P (e i) (e k) * Q (e k) (e j))
    (fun k => P (e i) k * Q k (e j)) (fun _ => rfl)

theorem passiveChange_mul (hu : U * V = 1) :
    passiveChange e U * passiveChange e V = 1 := by
  unfold passiveChange
  rw [passive_reindex_mul, kron_retraction V U (1 : Matrix Y Y ℂ) 1 hu (Matrix.one_mul _)]
  ext i j
  simp [Matrix.one_apply]

theorem passiveChange_lift (hu : U * V = 1) (A : Matrix Y Y ℂ) :
    passiveChange e U * distinguishedLift e A * passiveChange e V =
      distinguishedLift e A := by
  unfold passiveChange distinguishedLift
  rw [passive_reindex_mul, passive_reindex_mul, kron_transport,
    Matrix.mul_one, hu, Matrix.one_mul, Matrix.mul_one]

theorem passiveChange_spec (hu : U * V = 1) (hv : V * U = 1) :
    passiveChange e U * passiveChange e V = 1 ∧
    passiveChange e V * passiveChange e U = 1 ∧
    ∀ A : Matrix Y Y ℂ, passiveChange e U * distinguishedLift e A * passiveChange e V =
      distinguishedLift e A :=
  ⟨passiveChange_mul e U V hu, passiveChange_mul e V U hv, passiveChange_lift e U V hu⟩

end Q484.Smooth
