import Q484.Compression.Vand

noncomputable section
namespace Q484.Compression

variable {G : Type*} [AddCommGroup G] {m : ℕ}

/-- The coefficient of order i in the exponential with frequency (χ,j). -/
def rectangleColumns (nodes : AddChar G ℂ → Fin m → ℂ) :
    Matrix (G × Fin m) (AddChar G ℂ × Fin m) ℂ :=
  Matrix.of fun x y => y.1 x.1 * taylorVandermonde (nodes y.1) x.2 y.2

variable [Fintype G] [Fintype (AddChar G ℂ)]

private def blockTaylor (nodes : AddChar G ℂ → Fin m → ℂ)
    (v : AddChar G ℂ × Fin m → ℂ) (p : AddChar G ℂ × Fin m) : ℂ :=
  (taylorVandermonde (nodes p.1)).mulVec (fun j => v (p.1,j)) p.2

private def liftFourier (v : AddChar G ℂ × Fin m → ℂ) (p : G × Fin m) : ℂ :=
  (AddChar.complexBasis G).equivFun.symm (fun χ => v (χ,p.2)) p.1

private theorem rectangle_factor (nodes : AddChar G ℂ → Fin m → ℂ) :
    (rectangleColumns nodes).mulVec = liftFourier ∘ blockTaylor nodes := by
  classical
  funext v p
  simp only [Function.comp_apply, liftFourier, Module.Basis.equivFun_symm_apply,
    Finset.sum_apply, Pi.smul_apply, AddChar.complexBasis_apply, smul_eq_mul,
    blockTaylor, Matrix.mulVec, dotProduct, rectangleColumns, Matrix.of_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro χ _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem liftFourier_bijective :
    Function.Bijective (liftFourier (G := G) (m := m)) := by
  let e := (AddChar.complexBasis G).equivFun
  let inv := fun (v : G × Fin m → ℂ) (p : AddChar G ℂ × Fin m) =>
    e (fun x => v (x,p.2)) p.1
  have left : Function.LeftInverse inv liftFourier := by
    intro v
    funext p
    exact congrFun (e.apply_symm_apply (fun χ => v (χ,p.2))) p.1
  have right : Function.RightInverse inv liftFourier := by
    intro v
    funext p
    exact congrFun (e.symm_apply_apply (fun x => v (x,p.2))) p.1
  exact ⟨left.injective, right.surjective⟩

/-- Each character has m nodes. Only within-character distinctness is needed. -/
theorem rectangleColumns_bijective {nodes : AddChar G ℂ → Fin m → ℂ}
    (h : ∀ χ, Function.Injective (nodes χ)) :
    Function.Bijective (rectangleColumns nodes).mulVec := by
  rw [rectangle_factor]
  apply liftFourier_bijective.comp
  let inv := fun (v : AddChar G ℂ × Fin m → ℂ) (p : AddChar G ℂ × Fin m) =>
    ((taylorVandermonde (nodes p.1))⁻¹).mulVec (fun j => v (p.1,j)) p.2
  have left : Function.LeftInverse inv (blockTaylor nodes) := by
    intro v
    funext p
    let A := taylorVandermonde (nodes p.1)
    change (A⁻¹).mulVec (A.mulVec (fun j => v (p.1,j))) p.2 = _
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A
      (isUnit_iff_ne_zero.mpr (taylorVandermonde_det_ne_zero (h p.1))), Matrix.one_mulVec]
  have right : Function.RightInverse inv (blockTaylor nodes) := by
    intro v
    funext p
    let A := taylorVandermonde (nodes p.1)
    change A.mulVec ((A⁻¹).mulVec (fun j => v (p.1,j))) p.2 = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A
      (isUnit_iff_ne_zero.mpr (taylorVandermonde_det_ne_zero (h p.1))), Matrix.one_mulVec]
  exact ⟨left.injective, right.surjective⟩

end Q484.Compression
