import Q484.Arch.GridEvaluation

namespace Q484.Local
open Finset Q484.Arch MvPolynomial
open scoped Classical
noncomputable section

variable {I W F Ξ : Type} [Field F] [DecidableEq I] [Fintype I] {d : ℕ}

def wordJet (a : Ξ → I → (Fin d → ℕ) → MvPolynomial W F) :
    List Ξ → I → (Fin d → ℕ) → MvPolynomial W F
  | [], _, k => if k = 0 then 1 else 0
  | u :: l, i, k => ∑ j ∈ Iic k, a u i (k - j) * wordJet a l i j

set_option maxHeartbeats 1200000 in
theorem wordRaw (D : Finset (Fin d → ℕ)) (hd : ∀ k ∈ D, ∀ l, l ≤ k → l ∈ D)
    (a : Ξ → I → (Fin d → ℕ) → MvPolynomial W F) (l : List Ξ) :
    polyGridJet D (wordJet a l) = (l.map (fun u => polyGridJet D (a u))).prod := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil]
    apply Matrix.ext
    rintro ⟨i,y⟩ ⟨j,x⟩
    simp only [polyGridJet, Matrix.of_apply, wordJet, Matrix.one_apply, Prod.mk.injEq,
      tsub_eq_zero_iff_le]
    by_cases hij : i = j
    · by_cases h : y = x
      · simp [hij, h]
      · simp [hij, h, ← ite_and]
        exact fun hxy hyx => h (le_antisymm hyx hxy)
    · simp [hij]
  | cons u l ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    apply Matrix.ext
    rintro ⟨i,y⟩ ⟨j,x⟩
    rw [Matrix.mul_apply]
    let T := univ.filter fun z : I × ↥D =>
      i = z.1 ∧ z.1 = j ∧ x.val ≤ z.2.val ∧ z.2.val ≤ y.val
    have restrict : ∀ z : I × ↥D, z ∈ univ → z ∉ T →
        polyGridJet D (a u) (i,y) z * polyGridJet D (wordJet a l) z (j,x) = 0 := by
      intro z _ hz
      simp only [T, mem_filter, mem_univ, true_and] at hz
      simp only [polyGridJet, Matrix.of_apply]
      split_ifs <;> first | exact zero_mul _ | exact mul_zero _ | tauto
    rw [← sum_subset (subset_univ T) restrict]
    by_cases h : i = j ∧ x.val ≤ y.val
    · obtain ⟨rfl, hxy⟩ := h
      simp only [polyGridJet, Matrix.of_apply, ite_true, if_pos hxy, wordJet]
      have sub (k : Fin d → ℕ) (hk : k ∈ Iic (y.val - x.val)) :
          x.val + k ≤ y.val := by
        rw [mem_Iic] at hk
        exact (add_le_add_right hk _).trans_eq (add_tsub_cancel_of_le hxy)
      refine sum_bij (fun k hk => (i, ⟨x.val+k,hd _ y.property _ (sub k hk)⟩))
        ?_ ?_ ?_ ?_
      · intro k hk
        exact mem_filter.mpr ⟨mem_univ _,rfl,rfl,le_self_add,sub k hk⟩
      · intro k hk m hm he
        exact add_left_cancel (congrArg (fun z : I × ↥D => z.2.val) he)
      · rintro ⟨r,z⟩ hz
        obtain ⟨_,rfl,_,hx,hy⟩ := mem_filter.mp hz
        refine ⟨z.val-x.val, mem_Iic.mpr (tsub_le_tsub_right hy _), ?_⟩
        exact Prod.ext rfl (Subtype.ext (add_tsub_cancel_of_le hx))
      · intro k hk
        have hx : x.val ≤ x.val + k := le_self_add
        simp only [ite_true, if_pos (sub k hk), if_pos hx, add_tsub_cancel_left,
          tsub_add_eq_tsub_tsub]
    · have he : T = ∅ := eq_empty_of_forall_notMem fun z hz => by
        obtain ⟨_,hi,hj,hx,hy⟩ := mem_filter.mp hz
        exact h ⟨hi.trans hj, hx.trans hy⟩
      simp only [he, sum_empty, polyGridJet, Matrix.of_apply]
      split_ifs <;> tauto

theorem wordRawReindex {X : Type} [Fintype X] [DecidableEq X]
    (D : Finset (Fin d → ℕ)) (hd : ∀ k ∈ D, ∀ l, l ≤ k → l ∈ D)
    (e : X ≃ I × ↥D) (a : Ξ → I → (Fin d → ℕ) → MvPolynomial W F) (l : List Ξ) :
    (polyGridJet D (wordJet a l)).submatrix e e =
      (l.map (fun u => (polyGridJet D (a u)).submatrix e e)).prod := by
  rw [wordRaw D hd]
  induction l with
  | nil => exact Matrix.submatrix_one_equiv e
  | cons u l ih =>
    simp only [List.map_cons, List.prod_cons, ← ih, Matrix.submatrix_mul_equiv]

end
end Q484.Local
