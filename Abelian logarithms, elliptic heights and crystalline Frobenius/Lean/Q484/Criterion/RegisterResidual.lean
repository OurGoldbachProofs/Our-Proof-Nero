import Q484.Criterion.ColumnRange
import Q484.Compression.DualGrid

namespace Q484.Criterion
open Matrix

variable {κ : Type} [Fintype κ] {w : ℕ} (N : ℕ)
    (A : Matrix κ (Fin w) ℤ) (D : Matrix (Fin w) κ ℤ)

theorem columnMap_residual [DecidableEq κ] (l : κ → ZMod N) :
    ColumnMap N (1 - A * D) l = l - ColumnMap N A (ColumnMap N D l) := by
  let f := Int.castRingHom (ZMod N)
  change (1 - A * D).map f *ᵥ l = l - A.map f *ᵥ (D.map f *ᵥ l)
  have h : (1 - A * D).map f = 1 - (A * D).map f := by
    ext i j
    change f ((1 : Matrix κ κ ℤ) i j - (A * D) i j) =
      (1 : Matrix κ κ (ZMod N)) i j - f ((A * D) i j)
    rw [map_sub, Matrix.one_apply, Matrix.one_apply]
    split <;> simp
  rw [h, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.map_mul, Matrix.mulVec_mulVec]

theorem registerTranspose (δ : κ → ℤ) (y : Fin w → ZMod N) :
    (∑ i, ((Aᵀ *ᵥ δ) i : ZMod N) * y i) =
      ∑ g, (δ g : ZMod N) * ColumnMap N A y g := by
  simp only [ColumnMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul,
    Int.coe_castRingHom, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => by ring

theorem registerResidual (δ : κ → ℤ) (l : κ → ZMod N) :
    (∑ g, (δ g : ZMod N) * l g) =
      (∑ i, ((Aᵀ *ᵥ δ) i : ZMod N) * ColumnMap N D l i) +
      ∑ g, (δ g : ZMod N) * (l g - ColumnMap N A (ColumnMap N D l) g) := by
  rw [registerTranspose N A δ (ColumnMap N D l)]
  simp only [mul_sub, Finset.sum_sub_distrib]
  abel

theorem registerResidualChar [NeZero N] (δ : κ → ℤ) (l : κ → ZMod N) :
    ZMod.stdAddChar (∑ g, (δ g : ZMod N) * l g) =
      ZMod.stdAddChar (∑ i, ((Aᵀ *ᵥ δ) i : ZMod N) * ColumnMap N D l i) *
      ZMod.stdAddChar (∑ g, (δ g : ZMod N) * (l g - ColumnMap N A (ColumnMap N D l) g)) := by
  rw [registerResidual N A D δ l, AddChar.map_add_eq_mul]

end Q484.Criterion
