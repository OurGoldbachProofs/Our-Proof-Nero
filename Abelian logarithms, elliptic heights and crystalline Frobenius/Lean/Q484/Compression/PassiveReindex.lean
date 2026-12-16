import Q484.Compression.MarkedGrid

namespace Q484.Compression
open scoped Kronecker

theorem passive_reindex {X Y P η : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq P]
    (e : X ≃ Y × P) (Z : Matrix η η ℂ) :
    let f := (e.prodCongr (Equiv.refl η)).trans (Equiv.prodAssoc Y P η)
    ((1 : Matrix X X ℂ) ⊗ₖ Z).submatrix f.symm f.symm =
      (1 : Matrix Y Y ℂ) ⊗ₖ ((1 : Matrix P P ℂ) ⊗ₖ Z) := by
  intro f
  apply marked_reverse
  ext ⟨x,i⟩ ⟨y,j⟩
  change (1 : Matrix X X ℂ) x y * Z i j =
    (1 : Matrix Y Y ℂ) (e x).1 (e y).1 * ((1 : Matrix P P ℂ) (e x).2 (e y).2 * Z i j)
  simp only [Matrix.one_apply]
  by_cases h : x = y
  · subst y
    simp
  · rw [ite_eq_right h,zero_mul]
    by_cases h1 : (e x).1 = (e y).1
    · have h2 : (e x).2 ≠ (e y).2 := fun h2 => h (e.injective (Prod.ext h1 h2))
      simp [h2]
    · simp [h1]

end Q484.Compression
