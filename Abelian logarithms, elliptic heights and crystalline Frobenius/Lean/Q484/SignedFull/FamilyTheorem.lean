import Q484.SignedFull.FamilySlopes
import Q484.SignedFull.RationalTripleSigned
import Q484.Signed.Normalization

namespace Q484.Signed
open Q484.Crystal Module

variable {I F L : Type} {ι : I → Type} [Field F] [Field L] [CharZero L] [Algebra F L]
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    {T : Matrix (Fin 2) (Fin 2) L} {q : ∀ i, ι i → L} {H : ∀ i, Sym2 (ι i) → L}

def CMFamilyTheorem (F : Type) [Field F] [Algebra F L] (T : Matrix (Fin 2) (Fin 2) L)
    (Ti : I → Matrix (Fin 2) (Fin 2) L) (q : ∀ i, ι i → L) (H : ∀ i, Sym2 (ι i) → L)
    (p : ℕ) (a : I → ℤ) : Prop :=
  let M := algebraicClosure (matrixField F T) L
  (∀ i, matrixField F T = matrixField F (Ti i)) ∧
  Algebra.trdeg F M ≤ 1 ∧
  (∀ {i j : I} {W : Submodule M (ι i → M)} {U : Submodule M (ι j → M)}
    (hw : W ≠ ⊥) (hu : U ≠ ⊥) {c d : M},
    cmFormValue (cmColumns (finBasis M W)) c (q i) (H i) = 0 →
    cmFormValue (cmColumns (finBasis M U)) d (q j) (H j) = 0 →
    (⟨i,W,c⟩ : Σ k, Submodule M (ι k → M) × M) = ⟨j,U,d⟩) ∧
  ∀ (l r α β : I → M), (∀ i, l i ≠ 0) → (∀ i, r i ≠ 0) → (∀ i, β i ≠ 0) →
    let slope := fun i => rationalSignedSlope p (a i) (α i) (β i)
    let y := fun j : I × Bool => signedRegulator (q j.1) (H j.1)
      ((l j.1) ^ Fintype.card (ι j.1) / (r j.1)^2) (slope j.1 j.2)
    (∃ exception : Option (I × Bool), AlgebraicIndependent M
      (fun j : {j : I × Bool // some j ≠ exception} => y j.val)) ∧
    Set.Subsingleton {j | y j = 0} ∧
    ∀ {i j : I} {U : Submodule ℚ (ι i → ℚ)} {W : Submodule ℚ (ι j → ℚ)}
      (_ : U ≠ ⊥) (_ : W ≠ ⊥) {b b' : Bool},
      cmFormValue (cmColumns (finBasis M (rationalExtend M U))) (slope i b) (q i) (H i) = 0 →
      cmFormValue (cmColumns (finBasis M (rationalExtend M W))) (slope j b') (q j) (H j) = 0 →
      (⟨i,U,b⟩ : Σ k, Submodule ℚ (ι k → ℚ) × Bool) = ⟨j,W,b'⟩

private theorem cmNonempty {E A : Type} [Field A] [AddCommGroup E] [Module A E]
    [FiniteDimensional A E] {W : Submodule A E} (hw : W ≠ ⊥) :
    Nonempty (Fin (finrank A W)) := by
  haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw
  exact ⟨⟨0,finrank_pos⟩⟩

set_option maxHeartbeats 3000000 in
theorem FamilyConclusions.complete (family : FamilyConclusions (F := F) T q H)
    (Ti : I → Matrix (Fin 2) (Fin 2) L) (common : ∀ i, matrixField F T = matrixField F (Ti i))
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : I → ℤ) (ha : ∀ i, (p : ℤ) ∣ a i) :
    CMFamilyTheorem F T Ti q H p a := by
  unfold CMFamilyTheorem
  intro M
  refine ⟨common,family.1,?_,?_⟩
  · intro i j W U hw hu c d zw zu
    haveI := cmNonempty hw
    haveI := cmNonempty hu
    exact family.2.1 zw zu
  intro l r α β hl hr hβ slope y
  have result := family.signed hp a ha l r α β hl hr hβ
  refine ⟨?_,?_,?_⟩
  · obtain ⟨exception,h⟩ := result.1
    refine ⟨exception,?_⟩
    simp only [y,signedRegulator_det]
    exact h
  · simp only [y,signedRegulator_det]
    exact result.2
  · intro i j U W hu hw b b' zu zw
    exact family.rational_sign hp a ha α β hβ hu hw zu zw

#print axioms FamilyConclusions.complete
end Q484.Signed
