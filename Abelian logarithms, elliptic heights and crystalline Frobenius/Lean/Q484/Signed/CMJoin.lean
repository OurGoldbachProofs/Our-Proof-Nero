import Q484.Signed.FiniteDefect
import Q484.Signed.CMFamily

namespace Q484.Signed

variable {ι K L : Type*} [Field K] [Field L] [Algebra K L]

theorem cmFiniteAdjoin [Finite ι] (x : ι → L)
    (h : Nat.card ι ≤ (Algebra.trdeg K
      (IntermediateField.adjoin K (Set.range x))).toNat + 1) :
    ∃ d : Option ι, AlgebraicIndependent K
      (fun i : {i : ι // some i ≠ d} => x i.val) := by
  let E := IntermediateField.adjoin K (Set.range x)
  let y : ι → E := fun i => ⟨x i, IntermediateField.subset_adjoin K _ (Set.mem_range_self i)⟩
  have he : (IntermediateField.adjoin K (Set.range y)).map E.val = E := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  let _ : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range y)) E := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    constructor
    intro a
    have ha : (a : L) ∈ (IntermediateField.adjoin K (Set.range y)).map E.val :=
      by rw [he]; exact a.property
    obtain ⟨b, hb, hba⟩ := ha
    have hba' : b = a := E.val.injective hba
    subst b
    exact isAlgebraic_algebraMap (⟨a, hb⟩ : IntermediateField.adjoin K (Set.range y))
  obtain ⟨d, hd⟩ := cmFiniteDefect (K := K) y h
  exact ⟨d, (E.val.algebraicIndependent_iff
    (x := fun i : {i : ι // some i ≠ d} => y i.val) E.val.injective).mpr hd⟩

/-- Lines 3903–3909. Each finite block uses its own generated field. -/
theorem cmJoin (x : ι × Bool → L)
    (h : ∀ b : Finset ι, 2 * b.card ≤
      (Algebra.trdeg K (IntermediateField.adjoin K
        (Set.range (fun i : {i : ι × Bool // i.1 ∈ b} => x i.val)))).toNat + 1) :
    ∃ d : Option (ι × Bool), AlgebraicIndependent K
      (fun i : {i : ι × Bool // some i ≠ d} => x i.val) := by
  classical
  apply cmFamily
  intro b
  let B := {i : ι × Bool // i.1 ∈ b}
  let e : B ≃ (↥b × Bool) :=
    ⟨fun i => (⟨i.val.1, i.property⟩, i.val.2),
      fun i => ⟨(i.1.val, i.2), i.1.property⟩, fun _ => rfl, fun _ => rfl⟩
  let _ : Finite B := Finite.of_injective e e.injective
  have hc : Nat.card B = 2 * b.card := by
    rw [Nat.card_congr e, Nat.card_prod]
    simp [Nat.card_eq_fintype_card, mul_comm]
  obtain ⟨d, hd⟩ := cmFiniteAdjoin (K := K) (fun i : B => x i.val)
    (hc.le.trans (h b))
  refine ⟨d.map Subtype.val, ?_⟩
  let f : {i : ι × Bool // i.1 ∈ b ∧ some i ≠ d.map Subtype.val} →
      {i : B // some i ≠ d} := fun i =>
    ⟨⟨i.val, i.property.1⟩, fun eq => i.property.2
      (congrArg (Option.map (Subtype.val : B → ι × Bool)) eq)⟩
  exact hd.comp f (fun _ _ he => Subtype.ext (congrArg
    (fun i : {i : B // some i ≠ d} => i.val.val) he))

end Q484.Signed
