import Mathlib

namespace Q484.Crystal
open MvPolynomial

theorem algebraic_sample (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    {ι : Type*} [Finite ι] (x : ι → L) :
    ∃ y : ι → AlgebraicClosure K, ∀ P : MvPolynomial ι K,
      eval₂Hom (algebraMap K L) x P = 0 →
      eval₂Hom (algebraMap K (AlgebraicClosure K)) y P = 0 := by
  classical
  letI := Fintype.ofFinite ι
  let f := eval₂Hom (algebraMap K L) x
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (RingHom.ker f)
    (RingHom.ker_isPrime f).ne_top
  letI : m.IsMaximal := hm
  letI : Field (MvPolynomial ι K ⧸ m) := Ideal.Quotient.field m
  letI : Module.Finite K (MvPolynomial ι K ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing K _
  let φ : (MvPolynomial ι K ⧸ m) →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let g := φ.comp (Ideal.Quotient.mkₐ K m)
  refine ⟨fun i => g (X i), ?_⟩
  intro P hP
  have he : aeval (R := K) (fun i => g (X i)) = g := by
    ext i
    simp
  change aeval (R := K) (fun i => g (X i)) P = 0
  rw [he]
  have hq : Ideal.Quotient.mkₐ K m P = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (hle (show P ∈ RingHom.ker f from hP))
  exact (congrArg φ hq).trans (map_zero φ)

end Q484.Crystal
