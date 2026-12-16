import Q484.Rank.ExtensionMultiple
import Q484.Rank.ExtensionRelations

namespace Q484.Rank
open CategoryTheory Q484.Geometry MvPolynomial Matrix
open scoped Classical CategoryTheory.MonObj
noncomputable section

variable {K L : Type} [Field K] [CharZero K] [NontriviallyNormedField L]
  [CharZero L] [Algebra K L] {d n : ℕ}

private theorem rank_of_generic_multiple (M : Matrix (Fin n) (Fin d) K)
    (N : Matrix (Fin d) (Fin n) K) (x : Fin d → L) (hx : AlgebraicIndependent K x)
    (m : ℤ) (hm : m ≠ 0)
    (h : m • x = Matrix.toLin' (N.map (algebraMap K L))
      (Matrix.toLin' (M.map (algebraMap K L)) x)) : M.rank = d := by
  have he : N * M = (m : K) • (1 : Matrix (Fin d) (Fin d) K) := by
    ext i j
    have hp : (∑ k, C ((N * M) i k) * X k) =
        (C (m : K) * X i : MvPolynomial (Fin d) K) := by
      apply hx
      have hi := (congrFun h i).symm
      rw [Pi.smul_apply, ← Int.cast_smul_eq_zsmul L, smul_eq_mul] at hi
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Finset.mul_sum, ← mul_assoc] at hi
      rw [Finset.sum_comm] at hi
      simpa only [map_sum, map_mul, aeval_C, aeval_X, map_intCast, Matrix.mul_apply,
        Finset.sum_mul] using hi
    have hv := congrArg (aeval (fun k => if k = j then (1 : K) else 0)) hp
    simpa [Matrix.one_apply, mul_ite] using hv
  have hleft : ((m : K)⁻¹ • N) * M = 1 := by
    rw [Matrix.smul_mul, he, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hm), one_smul]
  refine le_antisymm (by simpa using M.rank_le_card_width) ?_
  have hle := Matrix.rank_mul_le_right ((m : K)⁻¹ • N) M
  rw [hleft] at hle
  simpa using hle

variable [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K] [CompleteSpace L] [IsAlgClosed L]
  {A B : AbelianVariety K}

theorem extension_full_rank (main : allPlacesUniversalLogarithm)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (E : VectorExtension B) (G : VectorExtension A)
    (f : B.variety ⟶ A.variety) (g : A.variety ⟶ B.variety) [IsMonHom f] [IsMonHom g]
    (m : ℤ) (hm : m ≠ 0) (hfg : f ≫ g = B.multiplication m)
    (hE : E.universal) (hG : G.universal)
    (j : E.total ⟶ G.total) [IsMonHom j] (hj : j ≫ G.projection = E.projection ≫ f)
    (C : E.parameters (Fin d)) (hc : E.goodParameters C)
    (D : G.parameters (Fin n)) (hg : G.goodParameters D)
    (Q : E.points) (hy : B.cyclicDense (E.project (fieldSource K) Q)) :
    (E.coordinateMatrix C hc (D.pull j (MonObj.one_comp (X := fieldSource K) j))).rank = d := by
  obtain ⟨k, hk, _, hjk⟩ := extensionLift_multiple E G f g m hfg hE hG j hj
  obtain ⟨l, hn, hi⟩ := (main K p L hd B E hE).2 d C hc
  obtain ⟨r, hr, _⟩ := (main K p L hd A G hG).2 n D hg
  have hq : G.pointMap E k (E.pointMap G j Q) = m • Q := by
    apply Additive.toMul.injective
    change (Q.toMul ≫ j) ≫ k = (m • Q).toMul
    rw [Category.assoc, hjk, extensionMultiple_apply]
  have h := G.normalizedLog_natural D hg E k C hc p r hr l hn (E.pointMap G j Q)
  rw [hq, map_zsmul, E.normalizedLog_natural C hc G j D hg p l hn r hr Q] at h
  exact rank_of_generic_multiple _ _ _ (hi Q hy) m hm h

end
end Q484.Rank
