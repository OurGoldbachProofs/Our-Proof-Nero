import Q484.SignedFull.RationalTriple
namespace Q484.Signed
open Module

variable {I F L : Type} {ι : I → Type}
    [Field F] [Field L] [CharZero L] [Algebra F L]
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    {T : Matrix (Fin 2) (Fin 2) L} {q : ∀ i, ι i → L} {H : ∀ i, Sym2 (ι i) → L}
local notation "M" => algebraicClosure (matrixField F T) L

theorem FamilyConclusions.rational_triple (family : FamilyConclusions (F := F) T q H)
    {i j : I} {U : Submodule ℚ (ι i → ℚ)} {W : Submodule ℚ (ι j → ℚ)}
    (hu : U ≠ ⊥) (hw : W ≠ ⊥) {c d : M}
    (zu : cmFormValue (cmColumns (finBasis M (rationalExtend M U))) c (q i) (H i) = 0)
    (zw : cmFormValue (cmColumns (finBasis M (rationalExtend M W))) d (q j) (H j) = 0) :
    (⟨i,U,c⟩ : Σ k, Submodule ℚ (ι k → ℚ) × M) = ⟨j,W,d⟩ := by
  haveI := rationalExtend_pos M U hu
  haveI := rationalExtend_pos M W hw
  have e := family.2.1 zu zw
  have hij : i = j := congrArg Sigma.fst e
  subst j
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)
  have h := rationalExtend_injective M e₁
  rw [h,e₂]

noncomputable def rationalSignedSlope {K : Type} [Field K]
    (p : ℕ) (a : ℤ) (α β : K) (b : Bool) : K :=
  if b then signedSlope α β (2-a) ((1-(p : K))/p)
  else signedSlope α β ((p : K)-((a : K)-1)^2) (2-a)

theorem rationalSignedSlope_injective {K : Type} [Field K] [CharZero K]
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a)
    (α β : K) (hβ : β ≠ 0) :
    Function.Injective (rationalSignedSlope p a α β) := by
  obtain ⟨hu,hw,hd⟩ := signedFieldNonzero K hp a ha
  have hn : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have he := signedMatrix_det (p : K) (a : K) hn
  simp only [signedMatrix, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at he
  have ne : rationalSignedSlope p a α β false ≠ rationalSignedSlope p a α β true := by
    apply signedSlope_ne _ _ _ _ _ _ hu hw hβ
    rw [he]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hd)) hn
  intro x y h
  cases x <;> cases y
  · rfl
  · exact (ne h).elim
  · exact (ne h.symm).elim
  · rfl

theorem FamilyConclusions.rational_sign (family : FamilyConclusions (F := F) T q H)
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : I → ℤ) (ha : ∀ i, (p : ℤ) ∣ a i)
    (α β : I → M) (hβ : ∀ i, β i ≠ 0)
    {i j : I} {U : Submodule ℚ (ι i → ℚ)} {W : Submodule ℚ (ι j → ℚ)}
    (hu : U ≠ ⊥) (hw : W ≠ ⊥) {b b' : Bool}
    (zu : cmFormValue (cmColumns (finBasis M (rationalExtend M U)))
      (rationalSignedSlope p (a i) (α i) (β i) b) (q i) (H i) = 0)
    (zw : cmFormValue (cmColumns (finBasis M (rationalExtend M W)))
      (rationalSignedSlope p (a j) (α j) (β j) b') (q j) (H j) = 0) :
    (⟨i,U,b⟩ : Σ k, Submodule ℚ (ι k → ℚ) × Bool) = ⟨j,W,b'⟩ := by
  have e := family.rational_triple hu hw zu zw
  have hij : i = j := congrArg Sigma.fst e
  subst j
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj e).2)
  rw [e₁,rationalSignedSlope_injective hp (a i) (ha i) (α i) (β i) (hβ i) e₂]

end Q484.Signed
