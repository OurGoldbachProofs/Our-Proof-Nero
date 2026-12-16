import Mathlib

namespace Q484.Height

open Matrix
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

private theorem pencil_step (M : Matrix ι ι R) (q : ι → R) (i : ι) (r : R) :
    (M.updateCol i ((fun k => M k i) + r • q)).det =
      M.det + r * (M.updateCol i q).det := by
  rw [← cramer_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
    cramer_row_self M (fun k => M k i) i (fun _ => rfl), Pi.single_eq_same,
    smul_eq_mul, cramer_apply]

-- Paper 2415–2420. Keep the one-column replacement determinants invariant.
theorem pencil_det (B : Matrix ι ι R) (q : ι → R) (c : R) :
    (B + c • Matrix.vecMulVec q q).det =
      B.det + c * dotProduct q (B.adjugate.mulVec q) := by
  let M := fun s : Finset ι => Matrix.of fun k j =>
    if j ∈ s then B k j + (c * q j) * q k else B k j
  have aux (s : Finset ι) :
      (M s).det = B.det + ∑ j ∈ s, (c * q j) * (B.updateCol j q).det ∧
      ∀ j ∉ s, ((M s).updateCol j q).det = (B.updateCol j q).det := by
    induction s using Finset.induction_on with
    | empty =>
      have h : M ∅ = B := by ext; simp [M]
      simp [h]
    | @insert i s hi ih =>
      have h : M (insert i s) =
          (M s).updateCol i ((fun k => M s k i) + (c * q i) • q) := by
        ext k j
        by_cases e : j = i
        · subst j
          simp [M, hi]
        · simp [updateCol_ne e, M, e]
      constructor
      · rw [h, pencil_step, ih.1, ih.2 i hi, Finset.sum_insert hi]
        ring
      intro j hj
      have hne : j ≠ i := fun e => hj (Finset.mem_insert.mpr (Or.inl e))
      have hj' : j ∉ s := fun e => hj (Finset.mem_insert.mpr (Or.inr e))
      let N := (M s).updateCol j q
      have h' : (M (insert i s)).updateCol j q =
          N.updateCol i ((fun k => N k i) + (c * q i) • q) := by
        rw [h]
        ext k l
        by_cases e : l = j
        · subst l
          simp [N, updateCol_ne hne]
        by_cases f : l = i
        · subst l
          simp [N, updateCol_ne hne.symm]
        simp [N, updateCol_ne e, updateCol_ne f]
      have hz : (N.updateCol i q).det = 0 := by
        rw [← cramer_apply, cramer_row_self N q j (by intro k; simp [N]),
          Pi.single_eq_of_ne hne.symm]
      rw [h', pencil_step, hz, mul_zero, add_zero]
      exact ih.2 j hj'
  have h : B + c • Matrix.vecMulVec q q = M Finset.univ := by
    ext i j
    simp [M, Matrix.vecMulVec, mul_assoc, mul_comm, mul_left_comm]
  rw [h, (aux Finset.univ).1, ← cramer_eq_adjugate_mulVec, dotProduct, Finset.mul_sum]
  simp only [cramer_apply, mul_assoc]

-- Paper 2421–2424.
theorem pencil_diag (a : ι) (u v : R) :
    let B := Matrix.diagonal (fun i => if i = a then u else 1)
    let q := fun i => if i = a then v else 0
    B.det = u ∧ dotProduct q (B.adjugate.mulVec q) = v ^ 2 := by
  dsimp only
  constructor
  · rw [det_diagonal]
    simp
  · have h : (∏ j ∈ Finset.univ.erase a, if j = a then u else 1) = 1 := by
      exact Finset.prod_eq_one fun j hj => if_neg (Finset.mem_erase.mp hj).1
    rw [adjugate_diagonal, dotProduct, Finset.sum_eq_single a]
    · simp [mulVec, dotProduct, diagonal_apply, h, pow_two]
    · intro j _ hj
      simp [hj]
    · simp

end Q484.Height
