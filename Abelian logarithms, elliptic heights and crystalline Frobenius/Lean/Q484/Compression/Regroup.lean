import Q484.Compression.CharacterCount
import Q484.Compression.Blocks

noncomputable section
namespace Q484.Compression

variable {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
variable {d m N w : ℕ}

/-- Original frequencies, before grouping characters by their restrictions. -/
def ambientColumns (m : ℕ) (z : Fin d × AddChar G ℂ → ℂ) :
    Matrix (H × Fin m) (Fin d × AddChar G ℂ) ℂ :=
  Matrix.of fun x y => y.2 x.1.val * (z y ^ x.2.val / (x.2.val.factorial : ℂ))

variable [Fintype G] [Fintype (AddChar G ℂ)]

theorem exists_characterGrouping (hsize : Nat.card G = N ^ w)
    (hm : m * Nat.card H = d * N ^ w) :
    ∃ e : (Fin d × AddChar G ℂ) ≃ (AddChar H ℂ × Fin m),
      ∀ y, (e y).1 = complexAddCharRestriction H y.2 := by
  classical
  let f := fun y : Fin d × AddChar G ℂ => complexAddCharRestriction H y.2
  have fibers (φ : AddChar H ℂ) : Nonempty ({y // f y = φ} ≃ Fin m) := by
    let a : {y // f y = φ} ≃
        Fin d × {χ : AddChar G ℂ // complexAddCharRestriction H χ = φ} :=
      { toFun := fun y => (y.val.1, ⟨y.val.2, y.property⟩)
        invFun := fun y => ⟨(y.1, y.2.val), y.2.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hc := (Nat.card_congr a).trans (complexAddCharBlock_card H φ hsize hm)
    rw [Nat.card_eq_fintype_card] at hc
    exact ⟨Fintype.equivFinOfCardEq hc⟩
  let b := fun φ => Classical.choice (fibers φ)
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight b).trans (Equiv.sigmaEquivProd _ _)), fun _ => rfl⟩

/-- The original matrix is bijective when nodes separate frequencies
having the same restriction. No separation across blocks is required. -/
theorem ambientColumns_bijective (hsize : Nat.card G = N ^ w)
    (hm : m * Nat.card H = d * N ^ w)
    (z : Fin d × AddChar G ℂ → ℂ)
    (sep : ∀ a b : Fin d × AddChar G ℂ, complexAddCharRestriction H a.2 = complexAddCharRestriction H b.2 →
      z a = z b → a = b) :
    Function.Bijective (ambientColumns H m z).mulVec := by
  classical
  obtain ⟨e, he⟩ := exists_characterGrouping H hsize hm
  let nodes := fun (φ : AddChar H ℂ) (j : Fin m) => z (e.symm (φ,j))
  have res (y : AddChar H ℂ × Fin m) :
      complexAddCharRestriction H (e.symm y).2 = y.1 := by
    rw [← he, e.apply_symm_apply]
  have inj (φ : AddChar H ℂ) : Function.Injective (nodes φ) := by
    intro i j hij
    have hab := sep (e.symm (φ,i)) (e.symm (φ,j)) (by rw [res, res]) hij
    exact congrArg Prod.snd (e.symm.injective hab)
  let reindex : (Fin d × AddChar G ℂ → ℂ) ≃ (AddChar H ℂ × Fin m → ℂ) :=
    { toFun := fun v y => v (e.symm y)
      invFun := fun v y => v (e y)
      left_inv := fun v => by funext y; simp
      right_inv := fun v => by funext y; simp }
  have factor : (ambientColumns H m z).mulVec =
      (rectangleColumns nodes).mulVec ∘ reindex := by
    funext v x
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct]
    symm
    apply Fintype.sum_equiv e.symm
    intro y
    rw [rectangleColumns, Matrix.of_apply, taylorVandermonde_apply]
    change y.1 x.1 * (z (e.symm y) ^ x.2.val / (x.2.val.factorial : ℂ)) *
      v (e.symm y) = complexAddCharRestriction H (e.symm y).2 x.1 *
      (z (e.symm y) ^ x.2.val / (x.2.val.factorial : ℂ)) * v (e.symm y)
    rw [res]
  rw [factor]
  exact (rectangleColumns_bijective inj).comp reindex.bijective

end Q484.Compression
