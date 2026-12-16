import Q473Plus.Exact.WordProjection
namespace Q473Plus.Exact
open Q473Plus.Lie Finset
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A]
    [Module ℤ_[p] A]

noncomputable def bracketValue {n : ℕ} (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (x y : A) (w : BlockWord n) : A :=
  ((w.blocks.map Nat.factorial).prod : ℚ_[p])⁻¹ • rightBracket B x y w.letters

theorem projected_list {n k : ℕ} (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (hn : 3 ≤ n) (hk : 0 < k) (le : k ≤ n) (w : List (BlockWord n)) :
    ∃ t : List (DynkinTerm n), ∀ x y, (t.map fun a => a.value B x y).sum =
      ((-1 : ℚ_[p])^(k+1) / k / n) • (w.map (bracketValue B x y)).sum := by
  induction w with
  | nil => exact ⟨[],by simp⟩
  | cons a w ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨u,hu⟩ := project_block (A := A) (p := p) a hn hk le
    have sign : (-1 : ℚ_[p])^(k+1) = 1 ∨ (-1 : ℚ_[p])^(k+1) = -1 := by
      rcases Nat.even_or_odd (k+1) with he|ho
      · exact Or.inl he.neg_one_pow
      · exact Or.inr ho.neg_one_pow
    rcases sign with h|h
    · refine ⟨u::t,fun x y => ?_⟩
      simp only [List.map_cons,List.sum_cons,ht,hu,smul_add,bracketValue,smul_smul,h]
      congr 2
      simp only [div_eq_mul_inv,mul_inv]
      ring
    · refine ⟨signedTerm u true::t,fun x y => ?_⟩
      simp only [List.map_cons,List.sum_cons,ht,signed_value,ite_true,hu,smul_add,
        bracketValue,smul_smul,h,← neg_smul]
      congr 2
      simp only [div_eq_mul_inv,mul_inv]
      ring

theorem projected_sum {n : ℕ} (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (hn : 3 ≤ n) (w : ℕ → List (BlockWord n)) :
    ∃ t : List (DynkinTerm n), ∀ x y, (t.map fun a => a.value B x y).sum =
      (n : ℚ_[p])⁻¹ • ∑ k ∈ Icc 1 n, ((-1 : ℚ_[p])^(k+1) / k) •
        ((w k).map (bracketValue B x y)).sum := by
  generalize hs : Icc 1 n = s
  have sub : s ⊆ Icc 1 n := hs.ge
  clear hs
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert k s h ih =>
    obtain ⟨t,ht⟩ := ih (fun _ hi => sub (mem_insert_of_mem hi))
    have e := mem_Icc.mp (sub (mem_insert_self k s))
    obtain ⟨u,hu⟩ := projected_list B hn e.1 e.2 (w k)
    refine ⟨u++t,fun x y => ?_⟩
    rw [List.map_append,List.sum_append,ht,hu,Finset.sum_insert h,smul_add,
      smul_smul,div_eq_mul_inv _ (n : ℚ_[p]),mul_comm _ (n : ℚ_[p])⁻¹]
end Q473Plus.Exact
