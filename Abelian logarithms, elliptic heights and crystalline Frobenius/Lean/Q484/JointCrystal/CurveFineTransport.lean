import Q484.JointCrystal.CurveFineHeight
import Q484.Crystal.FrameDirection

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Criterion Q484.Readout MvPolynomial
variable {I K F : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
  [Field F] [CharZero F] [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
local notation "J" => PairIndex I


open Q484.Signed

open Module

theorem curve_fine_transport [IsAlgClosed K] {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (r : Basis (Fin 2) K M) (s : Basis (Fin 2) K N)
    (e : M ≃ₗ[K] N) (f : M →ₗ[K] M) (v : N →ₗ[K] N)
    (comm : ∀ x, v (e x) = e (f x))
    (A : Matrix (Fin 2) (Fin 2) F)
    (href : LinearMap.toMatrix r r f = A.map (algebraMap F K))
    (hvol : (LinearMap.toMatrix r s e.toLinearMap).det = 1)
    (n : ℤ) (hn : n ≠ 0) (q t : I → K) (g : J → K) (h : Sym2 I → K)
    (hsep : (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det) :
    let B := LinearMap.toMatrix s r e.symm.toLinearMap
    let T := LinearMap.toMatrix s s v
    ∀ (a b : matrixField F T) (ha : a ≠ 0)
    (formula : ∀ p : J, algebraMap (matrixField F T) K (a^2) * h (pairIndexEquiv I p) =
      g p - t p.val.1 * (algebraMap (matrixField F T) K a * q p.val.2) -
      algebraMap (matrixField F T) K b * (algebraMap (matrixField F T) K a * q p.val.1) *
        (algebraMap (matrixField F T) K a * q p.val.2))
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
    (data : CurveFullWindowInput e₀ (scaledMarks (n : K)
      (fun i j => if j = 0 then algebraMap (matrixField F T) K a * q i else t i) g)
      B U (rawFrame U D m)),
    AlgebraicIndependent (matrixField F T) (Sum.elim q h) := by
  intro B T a b ha formula e₀ U D m hu hd data
  obtain ⟨_,hb,ht⟩ := frame_direction r s e f v comm A href hvol
  exact curve_fine_height n hn q t g h A B T hb ht hsep a b ha formula e₀ U D m hu hd data

end Q484.JointCrystal

