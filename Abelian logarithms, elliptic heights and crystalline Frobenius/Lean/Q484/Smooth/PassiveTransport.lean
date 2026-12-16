import Q484.Compression.DistinguishedLift
import Q484.Compression.KronBasis

namespace Q484.Smooth
open Q484.Compression
open scoped Kronecker

variable {H : ℕ} {I J Y : Type*} [DecidableEq Y]
    (e : I ≃ Fin H × Y) (f : J ≃ Fin H × Y)
    (U V : Matrix (Fin H) (Fin H) ℂ)

noncomputable def passiveTransport : Matrix I J ℂ :=
  (U ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix e f

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype Y]

private theorem transport_reindex_mul {K : Type*} (g : K ≃ Fin H × Y)
    (P Q : Matrix (Fin H × Y) (Fin H × Y) ℂ) :
    P.submatrix e f * Q.submatrix f g = (P * Q).submatrix e g := by
  ext i j
  exact Fintype.sum_equiv f (fun k => P (e i) (f k) * Q (f k) (g j))
    (fun k => P (e i) k * Q k (g j)) (fun _ => rfl)

theorem passiveTransport_mul (huv : U * V = 1) :
    passiveTransport e f U * passiveTransport f e V = 1 := by
  unfold passiveTransport
  rw [transport_reindex_mul, kron_retraction V U (1 : Matrix Y Y ℂ) 1 huv (Matrix.one_mul _)]
  ext i j
  simp [Matrix.one_apply]

theorem passiveTransport_lift (huv : U * V = 1) (A : Matrix Y Y ℂ) :
    passiveTransport e f U * distinguishedLift f A * passiveTransport f e V =
      distinguishedLift e A := by
  unfold passiveTransport distinguishedLift
  rw [transport_reindex_mul, transport_reindex_mul, kron_transport,
    Matrix.mul_one, huv, Matrix.one_mul, Matrix.mul_one]

theorem passiveTransport_spec (huv : U * V = 1) (hvu : V * U = 1) :
    passiveTransport e f U * passiveTransport f e V = 1 ∧
    passiveTransport f e V * passiveTransport e f U = 1 ∧
    ∀ A : Matrix Y Y ℂ, passiveTransport e f U * distinguishedLift f A *
      passiveTransport f e V = distinguishedLift e A :=
  ⟨passiveTransport_mul e f U V huv, passiveTransport_mul f e V U hvu,
    passiveTransport_lift e f U V huv⟩

end Q484.Smooth
