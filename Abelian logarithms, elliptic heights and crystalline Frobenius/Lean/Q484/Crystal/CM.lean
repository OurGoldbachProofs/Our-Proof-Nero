import Mathlib

namespace Q484.Crystal

variable {K : Type*} [Field K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

/-- Entrywise descent of matrices, closed under ring operations. -/
def cmMatrices (F : Subfield K) : Subring M₂ where
  carrier := {A | ∀ i j, A i j ∈ F}
  zero_mem' := by intro i j; exact F.zero_mem
  one_mem' := by
    intro i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  add_mem' := by intro A B ha hb i j; exact F.add_mem (ha i j) (hb i j)
  neg_mem' := by intro A ha i j; exact F.neg_mem (ha i j)
  mul_mem' := by
    intro A B ha hb i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact F.add_mem (F.mul_mem (ha i 0) (hb 0 j)) (F.mul_mem (ha i 1) (hb 1 j))

/-- The involution swaps the two distinct eigenspaces. -/
theorem cm_anti_diagonal (J : M₂) {a b : K} (hab : a ≠ b)
    (h : J * !![a, 0; 0, b] = !![b, 0; 0, a] * J) :
    J 0 0 = 0 ∧ J 1 1 = 0 := by
  have h₀ := congrArg (fun X : M₂ => X 0 0) h
  have h₁ := congrArg (fun X : M₂ => X 1 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁
  constructor
  · exact (mul_eq_zero.mp (show J 0 0 * (a - b) = 0 by
      rw [mul_sub, h₀, mul_comm b, sub_self])).resolve_right (sub_ne_zero.mpr hab)
  · exact (mul_eq_zero.mp (show J 1 1 * (b - a) = 0 by
      rw [mul_sub, h₁, mul_comm a, sub_self])).resolve_right (sub_ne_zero.mpr hab.symm)

/-- Lines 3343–3349. All sums and products of algebraic matrices and
the quaternion generator descend after adjoining a single entry. -/
theorem cm_single_generator (F : Subfield K) (J : M₂) {a b q : K}
    (hab : a ≠ b) (h : J * !![a, 0; 0, b] = !![b, 0; 0, a] * J)
    (hq : q ∈ F) (hn : q ≠ 0) (hs : J * J = q • (1 : M₂)) :
    Subring.closure (insert J (cmMatrices F : Set M₂)) ≤
      cmMatrices (Subfield.closure ((F : Set K) ∪ {J 0 1})) := by
  let L := Subfield.closure ((F : Set K) ∪ {J 0 1})
  have incl : F ≤ L := fun _ hx => Subfield.subset_closure (Or.inl hx)
  have hx : J 0 1 ∈ L := Subfield.subset_closure (Or.inr rfl)
  obtain ⟨h₀, h₁⟩ := cm_anti_diagonal J hab h
  have hp := congrArg (fun X : M₂ => X 0 0) hs
  simp [Matrix.mul_apply, Fin.sum_univ_two, h₀] at hp
  have hn' : J 0 1 ≠ 0 := by
    intro he
    exact hn (by rw [← hp, he, zero_mul])
  have hy : J 1 0 ∈ L := by
    have he : J 1 0 = q / J 0 1 := (eq_div_iff hn').mpr (by rw [mul_comm, hp])
    rw [he]
    exact L.div_mem (incl hq) hx
  apply Subring.closure_le.mpr
  intro X hX
  change ∀ i j, X i j ∈ L
  rcases Set.mem_insert_iff.mp hX with rfl | hX
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [h₀, h₁, hx, hy]
  · exact fun i j => incl (show X i j ∈ F from
      (show ∀ i j, X i j ∈ F from hX) i j)

private theorem cm_solve (L : Subfield K) {a b c d x y : K}
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hd : d ∈ L)
    (hdet : a * d - b * c ≠ 0)
    (hu : a * x + b * y ∈ L) (hv : c * x + d * y ∈ L) :
    x ∈ L ∧ y ∈ L := by
  have hm := L.sub_mem (L.mul_mem ha hd) (L.mul_mem hb hc)
  constructor
  · have he : x = (d * (a * x + b * y) - b * (c * x + d * y)) /
        (a * d - b * c) := (eq_div_iff hdet).mpr (by ring)
    rw [he]
    exact L.div_mem (L.sub_mem (L.mul_mem hd hu) (L.mul_mem hb hv)) hm
  · have he : y = (a * (c * x + d * y) - c * (a * x + b * y)) /
        (a * d - b * c) := (eq_div_iff hdet).mpr (by ring)
    rw [he]
    exact L.div_mem (L.sub_mem (L.mul_mem ha hv) (L.mul_mem hc hu)) hm

/-- Lines 3373–3383. A projectively algebraic first column gives a
common two-generator field for every transported Betti operator. -/
theorem betti_two_generators (F : Subfield K) (B : M₂) (k : Fin 2)
    (hk : B k 0 ≠ 0) (hl : ∀ i, B i 0 / B k 0 ∈ F) (hd : B.det ≠ 0)
    (A X : M₂) (ha : ∀ i j, A i j ∈ F) (he : B * X = A * B) :
    X ∈ cmMatrices (Subfield.closure
      ((F : Set K) ∪ {B 0 1 / B k 0, B 1 1 / B k 0})) := by
  let L := Subfield.closure ((F : Set K) ∪ {B 0 1 / B k 0, B 1 1 / B k 0})
  have incl : F ≤ L := fun _ hx => Subfield.subset_closure (Or.inl hx)
  let C : M₂ := fun i j => B i j / B k 0
  have hc : ∀ i j, C i j ∈ L := by
    intro i j
    fin_cases j
    · exact incl (hl i)
    · fin_cases i
      · exact Subfield.subset_closure (Or.inr (Or.inl rfl))
      · exact Subfield.subset_closure (Or.inr (Or.inr rfl))
  have hn : C 0 0 * C 1 1 - C 0 1 * C 1 0 ≠ 0 := by
    have eq : C 0 0 * C 1 1 - C 0 1 * C 1 0 = B.det / (B k 0)^2 := by
      simp only [C, Matrix.det_fin_two, div_eq_mul_inv, ← inv_pow]
      ring
    rw [eq]
    exact div_ne_zero hd (pow_ne_zero 2 hk)
  have hu (i j : Fin 2) : C i 0 * X 0 j + C i 1 * X 1 j ∈ L := by
    have hij := congrArg (fun Y : M₂ => Y i j) he
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hij
    have eq : C i 0 * X 0 j + C i 1 * X 1 j =
        A i 0 * C 0 j + A i 1 * C 1 j := by
      simp only [C, div_eq_mul_inv]
      linear_combination (B k 0)⁻¹ * hij
    rw [eq]
    exact L.add_mem (L.mul_mem (incl (ha i 0)) (hc 0 j))
      (L.mul_mem (incl (ha i 1)) (hc 1 j))
  change ∀ i j, X i j ∈ L
  intro i j
  have h := cm_solve L (hc 0 0) (hc 0 1) (hc 1 0) (hc 1 1) hn (hu 0 j) (hu 1 j)
  fin_cases i
  · exact h.1
  · exact h.2

end Q484.Crystal
