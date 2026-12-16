import Q484.Rank.TupleLog
import Q484.Rank.StructuralFields
import Q484.Rank.AffineRelations

namespace Q484.Rank
open CategoryTheory Q484.Geometry MvPolynomial Matrix
open scoped Classical CategoryTheory.MonObj
noncomputable section
variable {K L J : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
  [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
  [Fintype J] {d n : ℕ}

theorem family_logs (main : allPlacesAbelianLogarithm)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (B A : AbelianVariety K) (f : J → (B.variety ⟶ A.variety)) [∀ j, IsMonHom (f j)]
    (C : B.parameters (Fin d)) (hc : B.goodParameters C)
    (D : A.parameters (Fin n)) (hg : A.goodParameters D)
    (log : A.points →+ (Fin n → L)) (hl : A.normalizedLog p D log)
    (x : J → A.points) (y : B.points) (hy : B.cyclicDense y)
    (a : ℕ) (ha : 0 < a) (hf : ∀ j, B.trivialExtension.pointMap A.trivialExtension (f j) y = a • x j) :
    let T := fun s (ij : Fin n × J) => B.trivialExtension.coordinateMatrix C
      (B.trivial_goodParameters C hc)
      (D.pull (f ij.2) (MonObj.one_comp (X := fieldSource K) (f ij.2))) ij.1 s
    ∃ u : Fin d → L, AlgebraicIndependent K u ∧
      ∀ i j, log (x j) i = ∑ s, algebraMap K L (T s (i,j)) * u s := by
  intro T
  obtain ⟨l,hn,hi⟩ := main K p L hd B d C hc
  refine ⟨_, independent_div_nat (l y) (hi y hy) a ha, ?_⟩
  intro i j
  have h := B.trivialExtension.normalizedLog_natural C (B.trivial_goodParameters C hc)
    A.trivialExtension (f j) D (A.trivial_goodParameters D hg) p l hn log hl y
  rw [hf, map_nsmul] at h
  have e := congrFun h i
  rw [Pi.smul_apply, ← Nat.cast_smul_eq_nsmul L, smul_eq_mul] at e
  rw [← inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr ha.ne' : (a : L) ≠ 0) (log (x j) i), e]
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

theorem family_conclusions (Y : Matrix (Fin n) J L) (T : Fin d → Fin n × J → K)
    (u : Fin d → L) (hu : AlgebraicIndependent K u)
    (he : ∀ i j, Y i j = ∑ s, algebraMap K L (T s (i,j)) * u s) :
    let M := Matrix.of (fun ij s => T s ij)
    let y := fun ij : Fin n × J => Y ij.1 ij.2
    RingHom.ker (aeval y : MvPolynomial (Fin n × J) K →ₐ[K] L) =
      Ideal.span (affineEquation (0 : Fin n × J → K) '' {v | v ᵥ* M = 0}) ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = M.rank ∧
    structuralRank K Y = Y.rank ∧ Y.rank = matrixSpaceRank K (Submodule.span K (Set.range T)) ∧
    structuralRank ℚ Y = matrixSpaceRank K (conjugateSpan (Submodule.span K (Set.range T))) := by
  intro M y
  obtain ⟨hi,ht⟩ := linear_relations M y u hu (funext fun ij => he ij.1 ij.2)
  obtain ⟨ha,hb⟩ := structuralRank_specialization K Y T u hu he
  exact ⟨hi,ht,ha,hb,rational_structuralRank_conjugates K Y T u hu he⟩

end
end Q484.Rank
