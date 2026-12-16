import Q484.JointCrystal.CurveFineTransport
import Q484.Signed.CrystalScale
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

/-- For the differential pullback v and s = (ω, η), the displayed matrix Φ
in v(s i) = ∑ j, Φ i j • s j has rows indexed by the source form.
LinearMap.toMatrix uses the images as columns, so the transport matrix
is already Φᵀ. The reference map f and href use the same column convention. -/
theorem curve_differential_columns {V : Type*} [AddCommGroup V] [Module K V]
    (s : Basis (Fin 2) K V) (v : V →ₗ[K] V) (Φ : Matrix (Fin 2) (Fin 2) K)
    (rows : ∀ i j, s.repr (v (s i)) j = Φ i j) :
    LinearMap.toMatrix s s v = Φ.transpose := by
  ext i j
  rw [LinearMap.toMatrix_apply,Matrix.transpose_apply]
  exact rows j i

theorem curve_signed_entries {V : Type*} [AddCommGroup V] [Module K V]
    (s : Basis (Fin 2) K V) (v : V →ₗ[K] V) (Φ : Matrix (Fin 2) (Fin 2) K)
    (rows : ∀ i j, s.repr (v (s i)) j = Φ i j) (p : ℕ) :
    let φ := LinearMap.toMatrix s s ((p : K)⁻¹ • v)
    φ = (p : K)⁻¹ • Φ.transpose ∧ φ 0 0 = Φ 0 0 / p ∧ φ 1 0 = Φ 0 1 / p := by
  intro φ
  have eq : φ = (p : K)⁻¹ • Φ.transpose := by
    rw [← curve_differential_columns s v Φ rows]
    exact map_smul (LinearMap.toMatrix s s) _ v
  exact ⟨eq,by simp [eq,div_eq_mul_inv,mul_comm],by simp [eq,div_eq_mul_inv,mul_comm]⟩

/-- Apply with v the differential pullback in the ordered basis s = (ω, η).
Both href and T use image columns. In particular β = T 1 0 / p = Φ 0 1 / p. -/
theorem curve_signed_transport [IsAlgClosed K] {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (r : Basis (Fin 2) K M) (s : Basis (Fin 2) K N)
    (e : M ≃ₗ[K] N) (f : M →ₗ[K] M) (v : N →ₗ[K] N)
    (comm : ∀ x, v (e x) = e (f x))
    (A : Matrix (Fin 2) (Fin 2) F)
    (href : LinearMap.toMatrix r r f = A.map (algebraMap F K))
    (hvol : (LinearMap.toMatrix r s e.toLinearMap).det = 1)
    (p : ℕ) (hp : p.Prime) (n : ℤ) (hn : n ≠ 0) (q t : I → K) (g : J → K) (h : Sym2 I → K)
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
    let φ := LinearMap.toMatrix s s ((p : K)⁻¹ • v)
    AlgebraicIndependent (matrixField F φ) (Sum.elim q h) ∧
      ∃ α β : matrixField F φ, (α : K) = φ 0 0 ∧ (β : K) = φ 1 0 ∧
        (α : K) = T 0 0 / (p : K) ∧ (β : K) = T 1 0 / (p : K) := by
  intro B T a b ha formula e₀ U D m hu hd data φ
  have hi := curve_fine_transport r s e f v comm A href hvol n hn q t g h hsep
    a b ha formula e₀ U D m hu hd data
  have scale : φ = (p : K)⁻¹ • T := map_smul (LinearMap.toMatrix s s) _ v
  exact fine_crystal_scale (F := F) q h T φ p (Nat.cast_ne_zero.mpr hp.ne_zero) scale hi

end Q484.JointCrystal

