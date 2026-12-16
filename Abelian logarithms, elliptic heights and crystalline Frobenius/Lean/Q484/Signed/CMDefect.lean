import Mathlib

namespace Q484.Signed

open Cardinal
universe u
variable {ι F : Type*} {K L : Type u} [Finite ι] [Field F] [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
  {x y : ι → L}

/-- Lines 3893–3905. Recovering the independent entries from the new
entries over K suffices, with no injectivity requirement on the new family. -/
theorem cmDefectOfMem (hx : AlgebraicIndependent F x) (hk : Algebra.trdeg F K ≤ 1)
    (hmem : ∀ i, x i ∈ IntermediateField.adjoin K (Set.range y)) :
    Nat.card ι ≤ (Algebra.trdeg K (IntermediateField.adjoin K (Set.range y))).toNat + 1 := by
  let E := IntermediateField.adjoin K (Set.range y)
  let v : ι → E := fun i => ⟨y i, IntermediateField.subset_adjoin K _ (Set.mem_range_self i)⟩
  have he : (IntermediateField.adjoin K (Set.range v)).map E.val = E := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  let _ : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range v)) E := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    constructor
    intro a
    have ha : (a : L) ∈ (IntermediateField.adjoin K (Set.range v)).map E.val :=
      by rw [he]; exact a.property
    obtain ⟨b, hb, hba⟩ := ha
    have hba' : b = a := E.val.injective hba
    subst b
    exact isAlgebraic_algebraMap (⟨a, hb⟩ : IntermediateField.adjoin K (Set.range v))
  let z : ι → E := fun i => ⟨x i, hmem i⟩
  have hz : AlgebraicIndependent F z :=
    AlgebraicIndependent.of_comp (x := z) (E.val.restrictScalars F) hx
  have hf : Algebra.trdeg K E < ℵ₀ :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range v)).trans_lt
      (Cardinal.mk_lt_aleph0_iff.mpr (Set.finite_range v).to_subtype)
  have bound := hz.lift_cardinalMk_le_trdeg
  rw [← trdeg_add_eq F K (A := E)] at bound
  have hkf : Algebra.trdeg F K < ℵ₀ := hk.trans_lt (by simp)
  have hfin : Algebra.trdeg F K + Algebra.trdeg K E < ℵ₀ := add_lt_aleph0 hkf hf
  have result := Cardinal.toNat_le_toNat bound (Cardinal.lift_lt_aleph0.mpr hfin)
  rw [Cardinal.toNat_lift, Cardinal.toNat_lift, Cardinal.toNat_add hkf hf, add_comm] at result
  exact result.trans (Nat.add_le_add_left (by simpa using Cardinal.toNat_le_toNat hk (by simp)) _)

theorem cmDefect (hx : AlgebraicIndependent F x) (hk : Algebra.trdeg F K ≤ 1) :
    Nat.card ι ≤ (Algebra.trdeg K (IntermediateField.adjoin K (Set.range x))).toNat + 1 :=
  cmDefectOfMem hx hk (fun i => IntermediateField.subset_adjoin K _ (Set.mem_range_self i))

theorem cmDefectOfEq (hx : AlgebraicIndependent F x) (hk : Algebra.trdeg F K ≤ 1)
    (heq : IntermediateField.adjoin K (Set.range x) = IntermediateField.adjoin K (Set.range y)) :
    Nat.card ι ≤ (Algebra.trdeg K (IntermediateField.adjoin K (Set.range y))).toNat + 1 := by
  rw [← heq]
  exact cmDefect hx hk

end Q484.Signed
