import Q473Plus.Exact.FreeTransport
namespace Q473Plus.Exact
open Finset
variable {p : ℕ} [Fact p.Prime]
variable {A : Type} [Ring A] [Algebra ℚ_[p] A]
noncomputable def WordTable.raw (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] A]
    (a : WordTable) (x y : A) (n : ℕ) := ((a n).map (rawBlock p x y)).sum

theorem raw_join {n m : ℕ} (x y : A) (u : BlockWord n) (v : BlockWord m) :
    rawBlock p x y (u.join v) = rawBlock p x y u * rawBlock p x y v := by
  simp only [rawBlock,BlockWord.join,List.map_append,List.prod_append,Nat.cast_mul,mul_inv,
    mul_smul,smul_mul_assoc,mul_smul_comm]
  exact smul_comm _ _ _

noncomputable def rawConv (u v : ℕ → A) (n : ℕ) : A :=
  ∑ ij ∈ antidiagonal n, u ij.1 * v ij.2

theorem raw_pairs (x y : A) {i j n : ℕ} (e : i+j=n)
    (u : List (BlockWord i)) (v : List (BlockWord j)) :
    ((u.flatMap fun a => v.map fun b => (e ▸ a.join b : BlockWord n)).map
      (rawBlock p x y)).sum =
      (u.map (rawBlock p x y)).sum * (v.map (rawBlock p x y)).sum := by
  subst n
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.map_cons,List.sum_cons,add_mul,List.flatMap_cons,List.map_append,
      List.sum_append,ih]
    congr 1
    clear ih
    induction v with
    | nil => simp
    | cons b v ih => simp only [List.map_cons,List.sum_cons,mul_add,raw_join,ih]

theorem raw_flat {ι : Type} (s : List ι) (f : ι → List A) :
    (s.flatMap f).sum = (s.map fun i => (f i).sum).sum := by
  induction s with
  | nil => rfl
  | cons a s ih => simp only [List.flatMap_cons,List.sum_append,List.map_cons,List.sum_cons,ih]

theorem raw_range (f : ℕ → A) (n : ℕ) :
    (∑ i ∈ Finset.range n, f i) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,List.range_succ,List.map_append,List.sum_append,ih];simp

theorem WordTable.raw_mul (x y : A) (a b : WordTable) (n : ℕ) :
    (a.mul b).raw p x y n = rawConv (a.raw p x y) (b.raw p x y) n := by
  unfold WordTable.raw WordTable.mul rawConv
  rw [List.map_flatMap,raw_flat,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    raw_range]
  congr 1
  apply List.map_congr_left
  intro i hi
  have h := Nat.le_of_lt_succ (List.mem_range.mp hi)
  simp only [dif_pos h]
  exact raw_pairs _ _ (Nat.add_sub_of_le h) _ _
end Q473Plus.Exact
