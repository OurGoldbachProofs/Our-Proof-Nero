import Q484.Compression.Trunc

namespace Q484.Compression

variable {ι K : Type*} [Field K] (d : ι → ℕ) (J : ℕ)

def properRestriction (A : Matrix ι ι K) : Matrix {i // d i < J} {i // d i < J} K :=
  A.submatrix Subtype.val Subtype.val

variable [Fintype ι] [DecidableEq ι]

local notation "P" => (properProjection d J : Matrix ι ι K)
local notation "Res" => properRestriction d J

theorem properRestriction_mul (A B : Matrix ι ι K) :
    Res A * Res B = Res (A * P * B) := by
  ext i j
  change (Res A * Res B) i j = (A * P * B) i.val j.val
  rw [Matrix.mul_apply, Matrix.mul_apply]
  let g := fun k => (A * P) i.val k * B k j.val
  let v := (Subtype.val : {k // d k < J} → ι)
  calc
    _ = ∑ k, g (v k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [g, v, properProjection, Matrix.mul_diagonal, k.property, properRestriction]
    _ = ∑ k ∈ Finset.univ.image v, g k :=
      (Finset.sum_image (show Function.Injective v from Subtype.val_injective).injOn).symm
    _ = _ := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro k _ hk
      have h : ¬d k < J := fun h => hk (Finset.mem_image.mpr
        ⟨⟨k,h⟩, Finset.mem_univ _, rfl⟩)
      simp [g, properProjection, Matrix.mul_diagonal, h]

theorem properRestriction_sandwich (A : Matrix ι ι K) :
    Res (P * A * P) = Res A := by
  ext i j
  simp [properRestriction, properProjection, Matrix.mul_diagonal, Matrix.diagonal_mul,
    i.property, j.property]

theorem projected_rank_le (C M D T : Matrix ι ι K) :
    (Res T - Res C * Res M * Res D).rank ≤
      (P * T * P - P * C * P * M * P * (D * P)).rank := by
  rw [properRestriction_mul, properRestriction_mul]
  have eqn : P * C * P * M * P * (D * P) = P * (C * P * M * P * D) * P := by
    simp only [Matrix.mul_assoc]
  rw [eqn]
  refine le_trans ?_ (Matrix.rank_submatrix_le
    (P * T * P - P * (C * P * M * P * D) * P)
    (Subtype.val : {i // d i < J} → ι) (Subtype.val : {i // d i < J} → ι))
  change _ ≤ (Res (P * T * P) - Res (P * (C * P * M * P * D) * P)).rank
  rw [properRestriction_sandwich, properRestriction_sandwich]

theorem properRestriction_inverse (C D : Matrix ι ι K) (hD : P * D * P = D * P)
    (hCD : C * D = 1) : Res C * Res D = 1 := by
  rw [properRestriction_mul, ← properRestriction_sandwich]
  have h : P * (C * P * D) * P = P * (C * D) * P := by
    rw [Matrix.mul_assoc P (C * P * D) P, Matrix.mul_assoc (C * P) D P,
      Matrix.mul_assoc C P (D * P), ← Matrix.mul_assoc P D P, hD]
    simp only [Matrix.mul_assoc]
  rw [h, hCD, properRestriction_sandwich]
  ext i j
  simp [properRestriction, Matrix.one_apply, Subtype.val_inj]

end Q484.Compression
