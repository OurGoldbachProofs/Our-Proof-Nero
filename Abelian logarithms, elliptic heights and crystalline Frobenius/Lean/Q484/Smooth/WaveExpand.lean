import Q484.Compression.GridStationDefs

noncomputable section
namespace Q484.Smooth
open Q484.Compression

variable {H m N s : ℕ} [NeZero N] {Y F : Fin m → Type*} {I : Type*}
    (e : I ≃ Fin H × (∀ j, Y j)) (f : ∀ j, Fin N ↪ F j)
    (A : ∀ j, Matrix (Y j) (F j) ℂ) (D : ∀ j, Matrix (F j) (Y j) ℂ)

def waveTerm (t : Fin (m*s) × Bool) (u : ℤ) (j : Fin m) : Matrix (Y j) (Y j) ℂ :=
  if j = gridActive t then (A j).submatrix id (f j) * cyclicShift N u *
      (D j).submatrix (f j) id
  else waveLeft f A j * waveRight f D j

private theorem wave_expand_product {J : Type*} [Fintype J] [DecidableEq J]
    (a : J) (c : ℂ) (v : J → ℂ) (r : ℕ → J → ℂ) (w : ℕ → ℂ) (S : Finset ℕ)
    (ha : v a = ∑ k ∈ S, w k * r k a)
    (ho : ∀ k j, j ≠ a → v j = r k j) :
    c * (∏ j, v j) = ∑ k ∈ S, w k * (c * ∏ j, r k j) := by
  rw [← Finset.prod_erase_mul _ v (Finset.mem_univ a), ha, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  have he : ∏ j ∈ Finset.univ.erase a, v j = ∏ j ∈ Finset.univ.erase a, r k j :=
    Finset.prod_congr rfl fun j hj => ho k j (Finset.mem_erase.mp hj).1
  rw [he, ← Finset.prod_erase_mul _ (r k) (Finset.mem_univ a)]
  ring

theorem waveStation_expand (x : ℝ) (t : Fin (m*s) × Bool) (w : ℕ → ℂ) (u : ℕ → ℤ) :
    distinguishedLift e (piMatrix (waveStation f A D x t w u)) =
      ∑ k ∈ Finset.range (2*⌊x^3/2⌋₊+1), w k •
        distinguishedLift e (piMatrix (waveTerm f A D t (u k))) := by
  ext i l : 1
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine wave_expand_product (gridActive t)
    ((1 : Matrix (Fin H) (Fin H) ℂ) (e i).1 (e l).1)
    (fun j => waveStation f A D x t w u j ((e i).2 j) ((e l).2 j))
    (fun k j => waveTerm f A D t (u k) j ((e i).2 j) ((e l).2 j))
    w (Finset.range (2*⌊x^3/2⌋₊+1)) ?_ ?_
  · simp only [waveStation, waveTerm, if_true, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  · intro k j hj
    simp only [waveStation, waveTerm, if_neg hj]

end Q484.Smooth

