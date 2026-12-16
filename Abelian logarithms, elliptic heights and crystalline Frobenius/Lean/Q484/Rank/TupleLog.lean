import Q484.Rank.AffineIndependent
import Q484.Geometry.LogNatural
import Q484.Geometry.Trivial

namespace Q484.Rank
open CategoryTheory Q484.Geometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
  [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
  {d n : ℕ}

theorem independent_div_nat (x : Fin d → L) (hx : AlgebraicIndependent K x)
    (a : ℕ) (ha : 0 < a) :
    AlgebraicIndependent K (fun j => (a : L)⁻¹ * x j) := by
  have he : ((a : K)⁻¹ • (1 : Matrix (Fin d) (Fin d) K)) * ((a : K) • 1) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr ha.ne'), one_smul]
  simpa [Matrix.one_apply, apply_ite (algebraMap K L), ite_mul] using linear_generic _ _ he x hx

theorem tuple_log (main : allPlacesAbelianLogarithm)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (B A : AbelianVariety K) (f : B.variety ⟶ A.variety) [IsMonHom f]
    (C : B.parameters (Fin d)) (hc : B.goodParameters C)
    (D : A.parameters (Fin n)) (hg : A.goodParameters D)
    (log : A.points →+ (Fin n → L)) (hl : A.normalizedLog p D log)
    (x : A.points) (y : B.points) (hy : B.cyclicDense y)
    (a : ℕ) (ha : 0 < a) (hf : B.trivialExtension.pointMap A.trivialExtension f y = a • x) :
    ∃ u : Fin d → L, AlgebraicIndependent K u ∧
      log x = fun i => ∑ j, algebraMap K L
        (B.trivialExtension.coordinateMatrix C (B.trivial_goodParameters C hc)
          (D.pull f (MonObj.one_comp (X := fieldSource K) f)) i j) * u j := by
  obtain ⟨l,hn,hi⟩ := main K p L hd B d C hc
  refine ⟨_, independent_div_nat (l y) (hi y hy) a ha, ?_⟩
  have h := B.trivialExtension.normalizedLog_natural C (B.trivial_goodParameters C hc)
    A.trivialExtension f D (A.trivial_goodParameters D hg) p l hn log hl y
  rw [hf, map_nsmul] at h
  funext i
  have e := congrFun h i
  rw [Pi.smul_apply, ← Nat.cast_smul_eq_nsmul L, smul_eq_mul] at e
  rw [← inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr ha.ne' : (a : L) ≠ 0) (log x i), e]
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end
end Q484.Rank

