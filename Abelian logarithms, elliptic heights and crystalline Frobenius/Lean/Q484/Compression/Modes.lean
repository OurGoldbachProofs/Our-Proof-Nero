import Q484.Compression.Columns
import Q484.Compression.Fourier

/-! §2, lines 718–727. A single Fourier change of coordinates works for
every displacement and scalar in the cyclic approximation. -/

noncomputable section
namespace Q484.Compression

variable {I G : Type*} [AddCommGroup G] [Fintype G]

def blockFourier (I G : Type*) [AddCommGroup G] [Fintype G] :
    (I × G → ℂ) ≃ₗ[ℂ] (I × AddChar G ℂ → ℂ) where
  toFun f p := (AddChar.complexBasis G).equivFun (fun x => f (p.1, x)) p.2
  invFun f p := (AddChar.complexBasis G).equivFun.symm (fun χ => f (p.1, χ)) p.2
  left_inv f := by
    funext ⟨i, x⟩
    exact congrFun ((AddChar.complexBasis G).equivFun.symm_apply_apply
      (fun y => f (i, y))) x
  right_inv f := by
    funext ⟨i, χ⟩
    exact congrFun ((AddChar.complexBasis G).equivFun.apply_symm_apply
      (fun ψ => f (i, ψ))) χ
  map_add' f g := by
    funext ⟨i, χ⟩
    exact congrFun (map_add (AddChar.complexBasis G).equivFun
      (fun y => f (i, y)) (fun y => g (i, y))) χ
  map_smul' r f := by
    funext ⟨i, χ⟩
    exact congrFun (map_smul (AddChar.complexBasis G).equivFun r
      (fun y => f (i, y))) χ

variable [Fintype I] [DecidableEq I] [DecidableEq G]

theorem cyclicMatrix_block (δ : G) (c : ℂ) (f : I × G → ℂ) (i : I) :
    (fun x => (cyclicMatrix δ c).mulVec f (i, x)) =
      rectangleShift c δ (fun x => f (i, x)) := by
  funext x
  change (∑ j : I × G, cyclicMatrix δ c (i, x) j * f j) = c * f (i, x - δ)
  rw [Finset.sum_eq_single (i, x - δ)]
  · simp [cyclicMatrix, blockTranslation]
  · intro j _ hj
    have h : (i, x) ≠ blockTranslation δ j := by
      intro e
      apply hj
      exact ((blockTranslation δ).symm_apply_eq.mpr e).symm
    simp [cyclicMatrix, h]
  · simp

theorem blockFourier_mulVec (δ : G) (c : ℂ) (f : I × G → ℂ)
    (i : I) (χ : AddChar G ℂ) :
    blockFourier I G ((cyclicMatrix δ c).mulVec f) (i, χ) =
      (c * χ (-δ)) * blockFourier I G f (i, χ) := by
  change (AddChar.complexBasis G).repr
    (fun x => (cyclicMatrix δ c).mulVec f (i, x)) χ = _
  rw [cyclicMatrix_block]
  exact rectangleShift_repr c δ (fun x => f (i, x)) χ

theorem blockFourier_conjugate (δ : G) (c : ℂ) (v : I × AddChar G ℂ → ℂ) :
    blockFourier I G ((cyclicMatrix δ c).mulVec ((blockFourier I G).symm v)) =
      (fun p => (c * p.2 (-δ)) * v p) := by
  funext ⟨i, χ⟩
  rw [blockFourier_mulVec, LinearEquiv.apply_symm_apply]

end Q484.Compression
