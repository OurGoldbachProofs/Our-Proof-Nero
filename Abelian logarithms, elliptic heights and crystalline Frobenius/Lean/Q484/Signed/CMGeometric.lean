import Q484.Signed.CMFrobenius
import Q484.Signed.CMTriple
import Q484.Signed.CMFiniteBlocks

namespace Q484.Signed
open Q484.Crystal

variable {L : Type*} [Field L]
local notation "M₂" => Matrix (Fin 2) (Fin 2) L

/-- Lines 3876–3935. The field is the relative algebraic closure
inside the receiving field, even for an infinite family of blocks. -/
theorem cm_triple_of_frobenius {I F : Type*} {ι : I → Type*}
    [Field F] [Algebra F L] [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    [∀ i, Nonempty (ι i)]
    (J P Q T : M₂) {a b : L} (hab : a ≠ b)
    (act : J * !![a,0;0,b] = !![a,0;0,b] * J ∨ J * !![a,0;0,b] = !![b,0;0,a] * J)
    (htr : J.trace ∈ (⊥ : IntermediateField F L))
    (hd : J.det ∈ (⊥ : IntermediateField F L)) (hne : J.det ≠ 0)
    (hp : P ∈ cmMatrices (⊥ : IntermediateField F L).toSubfield)
    (hq : Q ∈ cmMatrices (⊥ : IntermediateField F L).toSubfield)
    (ht : T = Q * J * P)
    (q : ∀ i, ι i → L) (H : ∀ i, Sym2 (ι i) → L)
    (marks : ∀ s : Finset I, AlgebraicIndependent F
      (fun z : Σ i : ↥s, ι i.val ⊕ Sym2 (ι i.val) =>
        Sum.elim (q z.1.val) (H z.1.val) z.2)) :
    let K := algebraicClosure (IntermediateField.adjoin F
      (Set.range (fun ij : Fin 2 × Fin 2 => T ij.1 ij.2))) L
    ∀ {i j : I} {W : Submodule K (ι i → K)} {U : Submodule K (ι j → K)}
      [Nonempty (Fin (Module.finrank K W))] [Nonempty (Fin (Module.finrank K U))]
      {c d : K},
      cmFormValue (cmColumns (Module.finBasis K W)) c (q i) (H i) = 0 →
      cmFormValue (cmColumns (Module.finBasis K U)) d (q j) (H j) = 0 →
      (⟨i,W,c⟩ : Σ k, Submodule K (ι k → K) × K) = ⟨j,U,d⟩ := by
  intro K i j W U _ _ c d hw hu
  have hk : Algebra.trdeg F K ≤ 1 := cm_closure_trdeg _
    (cm_frobenius_trdeg F J P Q T hab act htr hd hne hp hq ht)
  have hx := cm_finite_blocks (fun z : Σ i, ι i ⊕ Sym2 (ι i) =>
      Sum.elim (q z.1) (H z.1) z.2) marks
  let _ : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact cm_triple_unique q H hx hk hw hu

end Q484.Signed

