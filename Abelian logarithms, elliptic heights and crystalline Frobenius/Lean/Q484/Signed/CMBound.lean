import Q484.Signed.CMDefect
import Q484.Signed.CMJoin

namespace Q484.Signed

universe u

/-- Lines 3893–3909. The coefficients of the inverse change of coordinates
may vary by block. Only the common coefficient field costs transcendence degree. -/
theorem cmBound {ι F : Type*} {K L : Type u}
    [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] {x y : ι × Bool → L}
    (hx : AlgebraicIndependent F x) (hk : Algebra.trdeg F K ≤ 1)
    (hinv : ∀ i s, ∃ a b : K, x (i, s) =
      algebraMap K L a * y (i, false) + algebraMap K L b * y (i, true)) :
    ∃ d : Option (ι × Bool), AlgebraicIndependent K
      (fun j : {j : ι × Bool // some j ≠ d} => y j.val) := by
  classical
  apply cmJoin
  intro b
  let B := {i : ι × Bool // i.1 ∈ b}
  let e : B ≃ (↥b × Bool) :=
    ⟨fun i => (⟨i.val.1, i.property⟩, i.val.2),
      fun i => ⟨(i.1.val, i.2), i.1.property⟩, fun _ => rfl, fun _ => rfl⟩
  let _ : Finite B := Finite.of_injective e e.injective
  have hc : Nat.card B = 2 * b.card := by
    rw [Nat.card_congr e, Nat.card_prod]
    simp [Nat.card_eq_fintype_card, mul_comm]
  let E := IntermediateField.adjoin K (Set.range (fun i : B => y i.val))
  have hmem : ∀ i : B, x i.val ∈ E := by
    rintro ⟨⟨i, s⟩, hi⟩
    have hy (t : Bool) : y (i, t) ∈ E :=
      IntermediateField.subset_adjoin K _ ⟨(⟨(i, t), hi⟩ : B), rfl⟩
    obtain ⟨a, c, he⟩ := hinv i s
    change x (i, s) ∈ E
    rw [he]
    exact E.add_mem (E.mul_mem (E.algebraMap_mem a) (hy false))
      (E.mul_mem (E.algebraMap_mem c) (hy true))
  exact hc.ge.trans (cmDefectOfMem (y := fun i : B => y i.val)
    (hx.comp (Subtype.val : B → ι × Bool) Subtype.val_injective) hk hmem)

end Q484.Signed
