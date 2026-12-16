import Q484.Rank.BlockIdeal
import Q484.Rank.BlockRank
import Q484.Rank.AffineRelations
import Q484.Rank.RationalEquation

namespace Q484.Rank
open MvPolynomial Matrix

variable {I J R S K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
  [Algebra K L] [Fintype I] [Fintype J] [Fintype R] [Fintype S]

theorem mixed_relations_of_span (A : Matrix I J K) (B : Matrix R S ℚ) (b : I → K)
    (y : I → L) (w : R → L) (x : J → L) (z : S → L)
    (h : AlgebraicIndependent K (Sum.elim x z))
    (hy : y = fun i => algebraMap K L (b i) + ∑ j, algebraMap K L (A i j) * x j)
    (hw : w = fun r => ∑ s, algebraMap ℚ L (B r s) * z s)
    (H : Set (MvPolynomial R K))
    (hH : Ideal.span (affineEquation 0 '' {v | v ᵥ* B.map (algebraMap ℚ K) = 0}) =
      Ideal.span H) :
    RingHom.ker (aeval (Sum.elim y w) : MvPolynomial (I ⊕ R) K →ₐ[K] L) =
      Ideal.span (rename Sum.inl '' (affineEquation b '' {v | v ᵥ* A = 0}) ∪
                  rename Sum.inr '' H) ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (Sum.elim y w))) =
      ↑(A.rank + B.rank) := by
  have he : Sum.elim y w = fun i => algebraMap K L (Sum.elim b (0 : R → K) i) +
      ∑ j, algebraMap K L ((fromBlocks A 0 0 (B.map (algebraMap ℚ K))) i j) *
        Sum.elim x z j := by
    funext i
    cases i <;> simp [hy, hw, Fintype.sum_sum_type, ← IsScalarTower.algebraMap_apply ℚ K L]
  obtain ⟨hi, ht⟩ := affine_relations _ _ _ _ h he
  exact ⟨hi.trans (block_ideal _ _ _ H hH), ht.trans (congrArg Nat.cast (block_rank A B))⟩

theorem mixed_relations (A : Matrix I J K) (B : Matrix R S ℚ) (b : I → K)
    (y : I → L) (w : R → L) (x : J → L) (z : S → L)
    (h : AlgebraicIndependent K (Sum.elim x z))
    (hy : y = fun i => algebraMap K L (b i) + ∑ j, algebraMap K L (A i j) * x j)
    (hw : w = fun r => ∑ s, algebraMap ℚ L (B r s) * z s) :
    RingHom.ker (aeval (Sum.elim y w) : MvPolynomial (I ⊕ R) K →ₐ[K] L) =
      Ideal.span (rename Sum.inl '' (affineEquation b '' {v | v ᵥ* A = 0}) ∪
        rename Sum.inr '' ((fun u : R → ℚ => affineEquation (0 : R → K)
          (fun r => algebraMap ℚ K (u r))) '' {u | u ᵥ* B = 0})) ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (Sum.elim y w))) =
      ↑(A.rank + B.rank) := by
  refine mixed_relations_of_span A B b y w x z h hy hw _ ?_
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    exact rational_equation B v hv
  · apply Ideal.span_mono
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨fun r => algebraMap ℚ K (u r), ?_, rfl⟩
    change u ᵥ* B = 0 at hu
    change (fun r => algebraMap ℚ K (u r)) ᵥ* B.map (algebraMap ℚ K) = 0
    funext s
    simpa [vecMul, dotProduct] using congrArg (algebraMap ℚ K) (congrFun hu s)

theorem mixed_relations_integral (A : Matrix I J K) (B : Matrix R S ℚ) (b : I → K)
    (y : I → L) (w : R → L) (x : J → L) (z : S → L)
    (h : AlgebraicIndependent K (Sum.elim x z))
    (hy : y = fun i => algebraMap K L (b i) + ∑ j, algebraMap K L (A i j) * x j)
    (hw : w = fun r => ∑ s, algebraMap ℚ L (B r s) * z s) :
    RingHom.ker (aeval (Sum.elim y w) : MvPolynomial (I ⊕ R) K →ₐ[K] L) =
      Ideal.span (rename Sum.inl '' (affineEquation b '' {v | v ᵥ* A = 0}) ∪
        rename Sum.inr '' ((fun u : R → ℤ => affineEquation (0 : R → K)
          (fun r => (u r : K))) '' {u | (fun r => (u r : ℚ)) ᵥ* B = 0})) ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (Sum.elim y w))) =
      ↑(A.rank + B.rank) := by
  refine mixed_relations_of_span A B b y w x z h hy hw _ ?_
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    exact integer_equation B v hv
  · apply Ideal.span_mono
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨fun r => (u r : K), ?_, rfl⟩
    change (fun r => (u r : ℚ)) ᵥ* B = 0 at hu
    change (fun r => (u r : K)) ᵥ* B.map (algebraMap ℚ K) = 0
    funext s
    simpa [vecMul, dotProduct] using congrArg (algebraMap ℚ K) (congrFun hu s)

end Q484.Rank
