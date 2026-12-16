import Q484.Rank.TupleLog
import Q484.Rank.AffineRelations

namespace Q484.Rank
open CategoryTheory Q484.Geometry MvPolynomial Matrix
open scoped Classical CategoryTheory.MonObj
noncomputable section
variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
  [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
  {d n : ℕ} {A B : AbelianVariety K}

theorem extension_relations (main : allPlacesUniversalLogarithm)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (E : VectorExtension B) (G : VectorExtension A) (hE : E.universal)
    (j : E.total ⟶ G.total) [IsMonHom j]
    (C : E.parameters (Fin d)) (hc : E.goodParameters C)
    (D : G.parameters (Fin n)) (hg : G.goodParameters D)
    (log : G.points →+ (Fin n → L)) (hl : G.normalizedLog p D log)
    (R : G.points) (Q : E.points) (hy : B.cyclicDense (E.project (fieldSource K) Q))
    (a : ℕ) (ha : 0 < a) (c : Fin n → K)
    (hv : log (a • R - E.pointMap G j Q) = algebraMap K L ∘ c) :
    let M := E.coordinateMatrix C hc (D.pull j (MonObj.one_comp (X := fieldSource K) j))
    RingHom.ker (aeval (log R) : MvPolynomial (Fin n) K →ₐ[K] L) =
      Ideal.span (affineEquation (fun i => (a : K)⁻¹ * c i) '' {v | v ᵥ* M = 0}) ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (log R))) = M.rank := by
  intro M
  obtain ⟨l,hn,hi⟩ := (main K p L hd B E hE).2 d C hc
  apply affine_relations M _ _ _ (independent_div_nat (l Q) (hi Q hy) a ha)
  have h := E.normalizedLog_natural C hc G j D hg p l hn log hl Q
  rw [map_sub, map_nsmul, h, sub_eq_iff_eq_add] at hv
  funext i
  have e := congrFun hv i
  rw [Pi.smul_apply, ← Nat.cast_smul_eq_nsmul L, smul_eq_mul] at e
  rw [← inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr ha.ne' : (a : L) ≠ 0) (log R i), e]
  simp only [Pi.add_apply, Function.comp_apply, mul_add, map_mul, map_inv₀, map_natCast,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _)

end
end Q484.Rank
