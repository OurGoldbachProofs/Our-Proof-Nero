import Mathlib

open Filter
namespace GapsApp

private theorem prefix_bad_bound {B : ℕ → ℕ} (strict : StrictMono B) (zero : B 0 = 0)
    (k : ℕ) {P : ℕ → Prop} [DecidablePred P]
    (good : ∀ i n, B i + 1 ≤ n → n + k + 2 ≤ B (i+1) → P n)
    (n : ℕ) : ∃ j, B j ≤ n ∧
    n ≤ ((Finset.range n).filter P).card + (j+1)*(k+3) := by
  have cover (x : ℕ) : ∃ i, x < B (i+1) := ⟨x, strict.id_le (x+1)⟩
  have low (x : ℕ) : B (Nat.find (cover x)) ≤ x := by
    cases e : Nat.find (cover x) with
    | zero => simp [zero]
    | succ i =>
      exact le_of_not_gt (Nat.find_min (cover x) (show i < Nat.find (cover x) by omega))
  let j := Nat.find (cover n)
  let bad (i : ℕ) := insert (B i) (Finset.Ico (B (i+1) - (k+2)) (B (i+1)))
  refine ⟨j,low n,?_⟩
  have sub : Finset.range n ⊆ ((Finset.range n).filter P) ∪
      ((Finset.range (j+1)).biUnion bad) := by
    intro x hx
    have lt := Finset.mem_range.mp hx
    by_cases h : P x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h⟩)
    apply Finset.mem_union_right
    have hi := Nat.find_spec (cover x)
    have lo := low x
    have le : Nat.find (cover x) ≤ j :=
      Nat.find_min' (cover x) (lt_trans lt (Nat.find_spec (cover n)))
    refine Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le le), ?_⟩
    unfold bad
    rw [Finset.mem_insert, Finset.mem_Ico]
    by_cases e : x = B (Nat.find (cover x))
    · exact Or.inl e
    refine Or.inr ⟨Nat.sub_le_iff_le_add.mpr ?_,hi⟩
    by_contra! H
    apply h
    apply good (Nat.find (cover x)) x (by omega)
    simpa only [Nat.add_assoc] using H.le
  have bound (i : ℕ) : (bad i).card ≤ k+3 := by
    unfold bad
    apply le_trans (Finset.card_insert_le _ _)
    rw [Nat.card_Ico]
    omega
  have count : ((Finset.range (j+1)).biUnion bad).card ≤ (j+1)*(k+3) := by
    refine le_trans Finset.card_biUnion_le ?_
    simpa using Finset.sum_le_sum (s := Finset.range (j+1))
      (fun i _ => bound i)
  simpa only [Finset.card_range] using
    (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left count _))

open scoped Classical in
theorem block_density {B : ℕ → ℕ} (strict : StrictMono B) (zero : B 0 = 0)
    (growth : Tendsto (fun n => B (n+1)-B n) atTop atTop)
    (k : ℕ) {P : ℕ → Prop}
    (good : ∀ i n, B i + 1 ≤ n → n + k + 2 ≤ B (i+1) → P n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (1-ε) * n ≤ ((Finset.range n).filter P).card := by
  intro ε he
  obtain ⟨L,hl⟩ := exists_nat_gt (2*((k:ℝ)+3)/ε)
  have pos : 0 < (L:ℝ) := by exact lt_trans (by positivity) hl
  have hL := (div_lt_iff₀ he).mp hl
  obtain ⟨i,h⟩ := eventually_atTop.1 (growth.eventually (eventually_ge_atTop L))
  have lower (j : ℕ) : j*L ≤ B j + i*L := by
    induction j with
    | zero => simp
    | succ j ih =>
      by_cases u : i ≤ j
      · have hj : L ≤ B (j+1)-B j := h j u
        have lt : B j < B (j+1) := strict (Nat.lt_succ_self j)
        change (j+1)*L ≤ B (j+1) + i*L
        rw [Nat.succ_mul]
        omega
      · exact (Nat.mul_le_mul_right L (show j+1 ≤ i by omega)).trans (Nat.le_add_left _ _)
  filter_upwards [eventually_ge_atTop ((i+1)*L)] with n hn
  obtain ⟨j,b,c⟩ := prefix_bad_bound strict zero k good n
  have hj : (j+1)*L ≤ 2*n := by
    rw [Nat.succ_mul] at hn ⊢
    have := lower j
    omega
  have hj' : ((j:ℝ)+1)*L ≤ 2*n := by exact_mod_cast hj
  have hc : (n:ℝ) ≤ ((Finset.range n).filter P).card + ((j:ℝ)+1)*(k+3) := by exact_mod_cast c
  have paid : ((j:ℝ)+1)*(k+3) ≤ ε*n := by
    linarith only [mul_le_mul_of_nonneg_left hL.le (show (0:ℝ) ≤ j+1 by positivity),
      mul_le_mul_of_nonneg_left hj' he.le]
  linarith only [hc,paid]
#print axioms block_density
end GapsApp
