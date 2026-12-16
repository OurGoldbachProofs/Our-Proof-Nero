import Q484.SignedFull.Family
import Q484.Signed.FieldUnits

namespace Q484.Signed

theorem FamilyConclusions.signed {I F L : Type} {ι : I → Type}
    [Field F] [Field L] [CharZero L] [Algebra F L]
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    {T : Matrix (Fin 2) (Fin 2) L} {q : ∀ i, ι i → L} {H : ∀ i, Sym2 (ι i) → L}
    (family : FamilyConclusions (F := F) T q H)
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : I → ℤ) (ha : ∀ i, (p : ℤ) ∣ a i) :
    let M := algebraicClosure (matrixField F T) L
    ∀ (l r α β : I → M), (∀ i, l i ≠ 0) → (∀ i, r i ≠ 0) → (∀ i, β i ≠ 0) →
      let y := fun j : I × Bool =>
        let i := j.1
        let c := if j.2 then signedSlope (α i) (β i) (2 - a i) ((1 - (p : M)) / p)
          else signedSlope (α i) (β i) ((p : M) - ((a i : M) - 1)^2) (2 - a i)
        (algebraMap M L (l i) • ((Matrix.of fun a b => H i s(a,b)) +
          algebraMap M L c • Matrix.vecMulVec (q i) (q i))).det / (algebraMap M L (r i))^2
      (∃ exception : Option (I × Bool), AlgebraicIndependent M
        (fun j : {j : I × Bool // some j ≠ exception} => y j.val)) ∧
      Set.Subsingleton {j | y j = 0} := by
  intro M l r α β hl hr hβ
  refine family.2.2 l r
    (fun i => signedSlope (α i) (β i) ((p : M) - ((a i : M) - 1)^2) (2 - a i))
    (fun i => signedSlope (α i) (β i) (2 - a i) ((1 - (p : M)) / p)) hl hr ?_
  intro i
  obtain ⟨hu,hw,hd⟩ := signedFieldNonzero M hp (a i) (ha i)
  apply signedSlope_ne _ _ _ _ _ _ hu hw (hβ i)
  have hn : (p : M) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have he := signedMatrix_det (p : M) (a i) hn
  simp only [signedMatrix, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at he
  rw [he]
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hd)) hn

end Q484.Signed
