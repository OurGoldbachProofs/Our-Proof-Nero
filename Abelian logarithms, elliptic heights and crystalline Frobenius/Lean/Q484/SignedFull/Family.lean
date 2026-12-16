import Q484.Signed.CMGeometric
import Q484.Signed.CMSignedFamily

namespace Q484.Signed
open Q484.Crystal

def FamilyConclusions {I F L : Type} {ι : I → Type} [Field F] [Field L] [Algebra F L]
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (T : Matrix (Fin 2) (Fin 2) L) (q : ∀ i, ι i → L) (H : ∀ i, Sym2 (ι i) → L) : Prop :=
  let M := algebraicClosure (matrixField F T) L
  Algebra.trdeg F M ≤ 1 ∧
  (∀ {i j : I} {W : Submodule M (ι i → M)} {U : Submodule M (ι j → M)}
    [Nonempty (Fin (Module.finrank M W))] [Nonempty (Fin (Module.finrank M U))]
    {c d : M},
    cmFormValue (cmColumns (Module.finBasis M W)) c (q i) (H i) = 0 →
    cmFormValue (cmColumns (Module.finBasis M U)) d (q j) (H j) = 0 →
    (⟨i,W,c⟩ : Σ k, Submodule M (ι k → M) × M) = ⟨j,U,d⟩) ∧
  ∀ (l r c d : I → M), (∀ i, l i ≠ 0) → (∀ i, r i ≠ 0) → (∀ i, c i ≠ d i) →
    let y := fun j : I × Bool =>
      let i := j.1
      let s₀ := if j.2 then d i else c i
      (algebraMap M L (l i) • ((Matrix.of fun a b => H i s(a,b)) +
        algebraMap M L s₀ • Matrix.vecMulVec (q i) (q i))).det / (algebraMap M L (r i))^2
    (∃ exception : Option (I × Bool), AlgebraicIndependent M
      (fun j : {j : I × Bool // some j ≠ exception} => y j.val)) ∧
    Set.Subsingleton {j | y j = 0}

theorem family_of_marks {I F L : Type} {ι : I → Type} [Field F] [Field L] [Algebra F L]
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)]
    (q : ∀ i, ι i → L) (H : ∀ i, Sym2 (ι i) → L)
    (hx : AlgebraicIndependent F (fun z : Σ i, ι i ⊕ Sym2 (ι i) =>
      Sum.elim (q z.1) (H z.1) z.2))
    (T : Matrix (Fin 2) (Fin 2) L) (ht : Algebra.trdeg F (matrixField F T) ≤ 1) :
    FamilyConclusions (F := F) T q H := by
  unfold FamilyConclusions
  intro M
  let _ : IsScalarTower F M L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hk : Algebra.trdeg F M ≤ 1 := cm_closure_trdeg _ ht
  refine ⟨hk, ?_, ?_⟩
  · intro i j W U _ _ c d hw hu
    exact cm_triple_unique q H hx hk hw hu
  intro l r c d hl hr hcd y
  obtain ⟨ex, hi⟩ := cm_signed_regulators q H hx hk l r c d hl hr hcd
  refine ⟨⟨ex, hi⟩, ?_⟩
  have hz (j : I × Bool) (hj : y j = 0) : some j = ex := by
    by_contra h
    have hh : Transcendental M (y j) := hi.transcendental ⟨j,h⟩
    rw [hj] at hh
    exact hh isAlgebraic_zero
  intro i hi' j hj
  exact Option.some.inj ((hz i hi').trans (hz j hj).symm)

end Q484.Signed
