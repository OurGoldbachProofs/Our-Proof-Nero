import Q473Plus.Effect.TableDegree
import Q473Plus.Effect.CandidateActions

namespace Q473Plus.Effect.RankTables
open Matrix CornerTransport BasisCertificate
variable {R : Type*} [Ring R] {k a : ℕ} [NeZero a]

def productVector (U : ProductTable k) (x y : Fin k → ℤ) : Fin k → ℤ :=
  fun l => ∑ i, ∑ t, x i * y t * U t l i

def transferred (a d : ℕ) (U : ProductTable k)
    (B C : Matrix (Fin k) (Fin k) ℤ) : ProductTable k :=
  fun t l i => (C *ᵥ productVector U (fun q => B q i) (fun q => B q t)) l /
    ((a : ℤ) * d)

theorem transfer_eq (D : Coordinates (1 : R) k)
    (j : R →+ (Fin k → ℤ)) (U : ProductTable k) (d : ℕ) (hd : 0 < d)
    (mul : ∀ x y, productVector U (j x) (j y) = d • j (x*y))
    (B C : Matrix (Fin k) (Fin k) ℤ) (inv : C * B = a • (1 : Matrix (Fin k) (Fin k) ℤ))
    (base : ∀ x, B *ᵥ D.encode x = j x) :
    transferred a d U B C = regularCoefficients D := by
  have col (i : Fin k) : (fun q => B q i) = j (basisElement D i) := by
    rw [← base,basisElement,D.roundtrip,Matrix.mulVec_single_one]
    rfl
  funext t l i
  unfold transferred
  rw [col,col,mul,← base,Matrix.mulVec_smul,mulVec_mulVec,inv,smul_mulVec,one_mulVec]
  have coeff : D.encode (basisElement D i * basisElement D t) l =
      regularCoefficients D t l i := by
    have eq := D.right (Pi.single i 1) (basisElement D t)
    change D.encode (D.decode (Pi.single i 1) * basisElement D t) l = _
    rw [← eq,D.roundtrip,Matrix.mulVec_single_one]
    rfl
  have nz : (a : ℤ) * d ≠ 0 := mul_ne_zero
    (by exact_mod_cast NeZero.ne a) (by exact_mod_cast hd.ne')
  rw [Pi.smul_apply,Pi.smul_apply,nsmul_eq_mul,nsmul_eq_mul,coeff]
  rw [← mul_assoc,mul_comm (d : ℤ),Int.mul_ediv_cancel_left _ nz]

end Q473Plus.Effect.RankTables


