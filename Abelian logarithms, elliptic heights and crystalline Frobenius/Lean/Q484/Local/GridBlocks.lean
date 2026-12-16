import Q484.Local.SumGrid

namespace Q484.Local

variable {I G D R : Type*} {t : G → ℕ}

/-- Group only the point label, carrying its jet label unchanged. -/
def gridBlockIndex (e : I ≃ Σ g, Fin (t g)) (D : Type*) :
    I × D ≃ Σ g, Fin (t g) × D where
  toFun x := ⟨(e x.1).1, (e x.1).2, x.2⟩
  invFun x := (e.symm ⟨x.1, x.2.1⟩, x.2.2)
  left_inv := by rintro ⟨i,d⟩; simp
  right_inv := by
    rintro ⟨g,i,d⟩
    exact congrArg (fun x : Σ g, Fin (t g) => (⟨x.1,x.2,d⟩ : Σ g, Fin (t g) × D))
      (e.apply_symm_apply ⟨g,i⟩)

def gridBlockRestrict (e : I ≃ Σ g, Fin (t g)) (A : Matrix (I × D) (I × D) R)
    (g : G) : Matrix (Fin (t g) × D) (Fin (t g) × D) R :=
  A.submatrix (fun x => (e.symm ⟨g,x.1⟩, x.2)) (fun y => (e.symm ⟨g,y.1⟩, y.2))

variable [DecidableEq G] [Zero R]

theorem gridBlocks (e : I ≃ Σ g, Fin (t g)) (A : Matrix (I × D) (I × D) R)
    (block : ∀ i j : I × D, i.1 ≠ j.1 → A i j = 0) :
    A = sumGrid (gridBlockIndex e D) (gridBlockRestrict e A) := by
  ext i j : 2
  obtain ⟨⟨g,x⟩, rfl⟩ := (gridBlockIndex e D).symm.surjective i
  obtain ⟨⟨h,y⟩, rfl⟩ := (gridBlockIndex e D).symm.surjective j
  by_cases he : g = h
  · subst h
    rw [sumGrid_diag]
    rfl
  · rw [sumGrid_offdiag _ _ he]
    apply block
    change e.symm ⟨g,x.1⟩ ≠ e.symm ⟨h,y.1⟩
    intro eq
    exact he (congrArg Sigma.fst (e.symm.injective eq))

/-- Explicit point values on the diagonal blocks, without a polynomial lift. -/
theorem gridPointBlocks [DecidableEq I] (e : I ≃ Σ g, Fin (t g))
    (a : I → D → D → R) :
    (Matrix.of fun i j : I × D => if i.1 = j.1 then a j.1 i.2 j.2 else 0) =
      sumGrid (gridBlockIndex e D) (fun g => Matrix.of fun i j : Fin (t g) × D =>
        if i.1 = j.1 then a (e.symm ⟨g,j.1⟩) i.2 j.2 else 0) := by
  rw [gridBlocks e (Matrix.of fun i j : I × D =>
    if i.1 = j.1 then a j.1 i.2 j.2 else 0) (by intro i j h; simp [h])]
  congr 1
  funext g
  ext i j : 2
  simp [gridBlockRestrict, e.symm.injective.eq_iff]

end Q484.Local
