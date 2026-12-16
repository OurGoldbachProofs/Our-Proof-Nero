import Q484.Curve.CommonAlgebraic
import Q484.Geometry.Statement

namespace Q484.Curve
open Q484.Geometry MvPolynomial
open scoped Classical CategoryTheory.MonObj

variable {k E F ρ : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Fintype ρ]
  [NontriviallyNormedField E] [CharZero E] [CompleteSpace E] [IsAlgClosed E] [Algebra k E]
  [NontriviallyNormedField F] [CharZero F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]

/-- The logarithm of a multiple of a tuple, in the tangent coordinates
of its connected cyclic closure, provides the variables of a linear matrix.
The same differential and the same integer work at both places. -/
theorem common_of_cyclic_closures
    (main : allPlacesAbelianLogarithm)
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime] [NormedAlgebra ℚ_[p] E] [NormedAlgebra ℚ_[q] F]
    (hd : Dense {z : E | IsAlgebraic ℚ_[p] z})
    (hd' : Dense {z : F | IsAlgebraic ℚ_[q] z})
    (A : AbelianVariety k) (Γ : AddSubgroup A.points)
    (L : A.points →+ (ρ → E)) (N : A.points →+ (ρ → F))
    (closures : ∀ S : Set A.points, S.Finite →
      ∃ (B : AbelianVariety k) (d : ℕ) (C : B.parameters (Fin d)) (x : B.points)
        (m : ℕ) (f : S → B.points →+ A.points) (T : S → Matrix ρ (Fin d) k),
        B.goodParameters C ∧ B.cyclicDense x ∧ 0 < m ∧
        (∀ j : S, f j x = m • j.val) ∧
        (∀ l : B.points →+ (Fin d → E), B.normalizedLog p C l →
          ∀ j i, L (f j x) i = ∑ a, algebraMap k E (T j i a) * l x a) ∧
        (∀ l : B.points →+ (Fin d → F), B.normalizedLog q C l →
          ∀ j i, N (f j x) i = ∑ a, algebraMap k F (T j i a) * l x a)) :
    logPreimage Γ L E = logPreimage Γ N F ∧
    ∀ v : ρ → k, algebraMap k E ∘ v ∈ Submodule.span E (L '' (Γ : Set A.points)) ↔
      algebraMap k F ∘ v ∈ Submodule.span F (N '' (Γ : Set A.points)) := by
  suffices params : ∀ S : Set A.points, S.Finite →
      ∃ (n : ℕ) (M : Matrix ρ S (MvPolynomial (Fin n) k))
        (x : Fin n → E) (y : Fin n → F),
        AlgebraicIndependent k x ∧ AlgebraicIndependent k y ∧
        M.map (aeval x) = Matrix.of (fun i (j : S) => L j i) ∧
        M.map (aeval y) = Matrix.of (fun i (j : S) => N j i) from
    ⟨common_generic_span Γ L N params,common_algebraic_vectors Γ L N params⟩
  intro S hs
  obtain ⟨B,d,C,x,m,f,T,hc,hx,hm,hf,he,hg⟩ := closures S hs
  obtain ⟨l,hl,il⟩ := main k p E hd B d C hc
  obtain ⟨n,hn,in'⟩ := main k q F hd' B d C hc
  let M : Matrix ρ S (MvPolynomial (Fin d) k) :=
    Matrix.of fun i j => MvPolynomial.C ((m : k)⁻¹) *
      ∑ a, MvPolynomial.C (T j i a) * X a
  refine ⟨d,M,l x,n x,il x hx,in' x hx,?_,?_⟩
  · ext i j
    have e := he l hl j i
    rw [hf, map_nsmul, Pi.smul_apply, ← Nat.cast_smul_eq_nsmul E, smul_eq_mul] at e
    simp only [M, Matrix.map_apply, Matrix.of_apply, map_mul, aeval_C, map_inv₀,
      map_natCast, map_sum, aeval_X]
    rw [← e, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne')]
  · ext i j
    have e := hg n hn j i
    rw [hf, map_nsmul, Pi.smul_apply, ← Nat.cast_smul_eq_nsmul F, smul_eq_mul] at e
    simp only [M, Matrix.map_apply, Matrix.of_apply, map_mul, aeval_C, map_inv₀,
      map_natCast, map_sum, aeval_X]
    rw [← e, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne')]

end Q484.Curve

