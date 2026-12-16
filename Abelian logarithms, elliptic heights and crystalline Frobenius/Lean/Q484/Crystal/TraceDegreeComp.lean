import Q484.Crystal.TraceFiberDegree

namespace Q484.Crystal

variable {P Q T : Type*} [AddGroup P] [AddGroup Q] [AddGroup T]

theorem trace_kernel_comp_card (φ : P →+ Q) (ψ : Q →+ T) (surj : Function.Surjective φ) :
    Nat.card (ψ.comp φ).ker = Nat.card ψ.ker * Nat.card φ.ker := by
  choose s hs using surj
  let e : (ψ.comp φ).ker ≃ ψ.ker × φ.ker :=
    { toFun := fun x => (⟨φ x.val, x.property⟩, ⟨x.val - s (φ x.val), by
        change φ (x.val - s (φ x.val)) = 0
        rw [map_sub, hs, sub_self]⟩)
      invFun := fun y => ⟨y.2.val + s y.1.val, by
        change ψ (φ (y.2.val + s y.1.val)) = 0
        rw [map_add, show φ y.2.val = 0 from y.2.property, hs, zero_add]
        exact y.1.property⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun y => by
        have h : φ (y.2.val + s y.1.val) = y.1.val := by
          rw [map_add, show φ y.2.val = 0 from y.2.property, hs, zero_add]
        refine Prod.ext (Subtype.ext h) (Subtype.ext ?_)
        change y.2.val + s y.1.val - s (φ (y.2.val + s y.1.val)) = y.2.val
        rw [h, add_sub_cancel_right] }
  exact (Nat.card_congr e).trans (Nat.card_prod _ _)

variable {L M N U : Type*} [Field L] [Field M] [Field N] [Field U]
    [Algebra L M] [Algebra L N] [Algebra L U]

theorem trace_degree_comp (φ : P →+ Q) (ψ : Q →+ T) (surj : Function.Surjective φ)
    (p : M →ₐ[L] U) (q : N →ₐ[L] M)
    (dφ : letI := p.toRingHom.toAlgebra
          Algebra.IsSeparable M U ∧ Field.finSepDegree M U = Nat.card φ.ker)
    (dψ : letI := q.toRingHom.toAlgebra
          Algebra.IsSeparable N M ∧ Field.finSepDegree N M = Nat.card ψ.ker) :
    letI := (p.comp q).toRingHom.toAlgebra
    Algebra.IsSeparable N U ∧ Field.finSepDegree N U = Nat.card (ψ.comp φ).ker := by
  letI := p.toRingHom.toAlgebra
  letI := q.toRingHom.toAlgebra
  letI := (p.comp q).toRingHom.toAlgebra
  haveI : IsScalarTower N M U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsSeparable M U := dφ.1
  haveI : Algebra.IsSeparable N M := dψ.1
  refine ⟨Algebra.IsSeparable.trans N M U, ?_⟩
  rw [← Field.finSepDegree_mul_finSepDegree_of_isAlgebraic N M U,
    dψ.2, dφ.2, trace_kernel_comp_card φ ψ surj]

theorem trace_degree_factor (π : P →+ Q) (δ : Q →+ T) (surj : Function.Surjective π)
    (p : M →ₐ[L] U) (q : N →ₐ[L] M)
    (dπ : letI := p.toRingHom.toAlgebra
          Algebra.IsSeparable M U ∧ Field.finSepDegree M U = Nat.card π.ker)
    (dφ : letI := (p.comp q).toRingHom.toAlgebra
          Algebra.IsSeparable N U ∧ Field.finSepDegree N U = Nat.card (δ.comp π).ker)
    (hπ : Nat.card π.ker ≠ 0) :
    letI := q.toRingHom.toAlgebra
    (Algebra.IsSeparable N M ∧ Field.finSepDegree N M = Nat.card δ.ker) ∧
      Nat.card δ.ker = Nat.card (δ.comp π).ker / Nat.card π.ker := by
  letI := p.toRingHom.toAlgebra
  letI := q.toRingHom.toAlgebra
  letI := (p.comp q).toRingHom.toAlgebra
  haveI : IsScalarTower N M U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsSeparable M U := dπ.1
  haveI : Algebra.IsSeparable N U := dφ.1
  refine ⟨⟨⟨fun x => IsSeparable.tower_bot
    (Algebra.IsSeparable.isSeparable N (algebraMap M U x))⟩, ?_⟩, ?_⟩
  · apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hπ)
    rw [← trace_kernel_comp_card π δ surj, ← dπ.2,
      Field.finSepDegree_mul_finSepDegree_of_isAlgebraic N M U, dφ.2]
  · rw [trace_kernel_comp_card π δ surj, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hπ)]

end Q484.Crystal
