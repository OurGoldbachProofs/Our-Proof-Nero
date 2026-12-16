import Q484.Rank.MatrixSplit
import Q484.Rank.AffineIndependent

namespace Q484.Rank
open Cardinal

variable {K L I J : Type*} [Field K] [Field L] [Algebra K L]

private theorem trdeg_fin_adjoin {n : ℕ} (x : Fin n → L)
    (hx : AlgebraicIndependent K x) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range x)) = n := by
  let E := IntermediateField.adjoin K (Set.range x)
  let v : Fin n → E := fun i => ⟨x i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  have he : (IntermediateField.adjoin K (Set.range v)).map E.val = E := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  let _ : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range v)) E := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    constructor
    intro a
    have ha : (a : L) ∈ (IntermediateField.adjoin K (Set.range v)).map E.val := by
      rw [he]
      exact a.property
    obtain ⟨b, hb, hba⟩ := ha
    have hba' : b = a := E.val.injective hba
    subst b
    exact isAlgebraic_algebraMap (⟨a, hb⟩ : IntermediateField.adjoin K (Set.range v))
  have hv : AlgebraicIndependent K v := AlgebraicIndependent.of_comp (x := v) E.val hx
  have hu := Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range v)
  have hf := Cardinal.mk_lt_aleph0_iff.mpr (Set.finite_range v).to_subtype
  have ht := hu.trans_lt hf
  have hlow := Cardinal.toNat_le_toNat hv.lift_cardinalMk_le_trdeg
    (Cardinal.lift_lt_aleph0.mpr ht)
  rw [Cardinal.toNat_lift, Cardinal.toNat_lift] at hlow
  have hhigh : Nat.card (Set.range v) ≤ Nat.card (Fin n) :=
    Nat.card_le_card_of_surjective (Set.rangeFactorization v) Set.rangeFactorization_surjective
  have hn : (Algebra.trdeg K E).toNat = n := by
    simpa using le_antisymm ((Cardinal.toNat_le_toNat hu hf).trans hhigh) hlow
  change Algebra.trdeg K E = _
  rw [← Cardinal.cast_toNat_of_lt_aleph0 ht, hn]

private theorem eval_product {R : Type*} [Fintype R] [Fintype J]
    (U : Matrix I R K) (V : Matrix R J K) (x : J → L) (i : I) :
    (∑ j, algebraMap K L ((U * V) i j) * x j) =
      ∑ r, algebraMap K L (U i r) * ∑ j, algebraMap K L (V r j) * x j := by
  simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem affine_trdeg [Fintype I] [Fintype J] (A : Matrix I J K) (b : I → K)
    (x : J → L) (hx : AlgebraicIndependent K x) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (fun i =>
      algebraMap K L (b i) + ∑ j, algebraMap K L (A i j) * x j))) = A.rank := by
  classical
  obtain ⟨U, V, W, R, hU, hW, hR⟩ := rankFactor A
  let z := fun r => ∑ j, algebraMap K L (V r j) * x j
  have hz : AlgebraicIndependent K z := linear_generic V R hR x hx
  let y := fun i => algebraMap K L (b i) + ∑ j, algebraMap K L (A i j) * x j
  suffices he : IntermediateField.adjoin K (Set.range y) =
      IntermediateField.adjoin K (Set.range z) by
    change Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = _
    rw [he]
    exact trdeg_fin_adjoin z hz
  apply le_antisymm
  · let E := IntermediateField.adjoin K (Set.range z)
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    apply E.add_mem (E.algebraMap_mem (b i))
    have h := eval_product U V x i
    rw [hU] at h
    rw [h]
    apply sum_mem
    intro r _
    exact E.mul_mem (E.algebraMap_mem _) (IntermediateField.subset_adjoin K _ ⟨r, rfl⟩)
  · let E := IntermediateField.adjoin K (Set.range y)
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨r, rfl⟩
    change (∑ j, algebraMap K L (V r j) * x j) ∈ E
    have h := eval_product W A x r
    rw [hW] at h
    rw [h]
    apply sum_mem
    intro i _
    apply E.mul_mem (E.algebraMap_mem _)
    have hy : y i ∈ E := IntermediateField.subset_adjoin K _ ⟨i, rfl⟩
    simpa only [y, add_sub_cancel_left] using E.sub_mem hy (E.algebraMap_mem (b i))

end Q484.Rank
