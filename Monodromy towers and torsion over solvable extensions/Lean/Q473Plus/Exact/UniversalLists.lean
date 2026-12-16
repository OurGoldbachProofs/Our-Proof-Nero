import Q473Plus.Exact.UniversalExpansion
namespace Q473Plus.Exact
open Finset
variable {p : ℕ} [Fact p.Prime]

abbrev WordTable := ∀ n, List (BlockWord n)

def WordTable.mul (a b : WordTable) : WordTable := fun n =>
  (List.range (n+1)).flatMap fun i =>
    if h : i ≤ n then
      (a i).flatMap fun u => (b (n-i)).map fun v =>
        (Nat.add_sub_of_le h) ▸ u.join v
    else []

def ExpWord.table : ExpWord → WordTable
  | .letter a => fun n => [⟨List.replicate n a,[n],by simp,by simp⟩]
  | .mul a b => a.table.mul b.table

def WordTable.power (a : WordTable) : ℕ → WordTable
  | 0 => fun n => if h : n = 0 then [h.symm ▸ (⟨[],[],rfl,rfl⟩ : BlockWord 0)] else []
  | k+1 => (a.power k).mul (fun n => if n = 0 then [] else a n)

variable {A : Type} [NormedRing A] [NormedAlgebra ℚ_[p] A]
noncomputable def WordTable.eval (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] A]
    (a : WordTable) (x y : A) (n : ℕ) := ((a n).map (BlockWord.eval p x y)).sum

theorem eval_pairs (x y : A) {i j n : ℕ} (e : i+j=n)
    (u : List (BlockWord i)) (v : List (BlockWord j)) :
    ((u.flatMap fun a => v.map fun b => (e ▸ a.join b : BlockWord n)).map
      (BlockWord.eval p x y)).sum =
      (u.map (BlockWord.eval p x y)).sum * (v.map (BlockWord.eval p x y)).sum := by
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
    | cons b v ih => simp only [List.map_cons,List.sum_cons,mul_add,BlockWord.eval_join,ih]

theorem sum_flat_words {ι : Type} (s : List ι) (f : ι → List A) :
    (s.flatMap f).sum = (s.map fun i => (f i).sum).sum := by
  induction s with
  | nil => rfl
  | cons a s ih => simp only [List.flatMap_cons,List.sum_append,List.map_cons,List.sum_cons,ih]

theorem range_sum_words (f : ℕ → A) (n : ℕ) :
    (∑ i ∈ Finset.range n, f i) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,List.range_succ,List.map_append,List.sum_append,ih];simp

theorem WordTable.eval_mul (x y : A) (a b : WordTable) (n : ℕ) :
    (a.mul b).eval p x y n = orderedConvolution (a.eval p x y) (b.eval p x y) n := by
  unfold WordTable.eval WordTable.mul orderedConvolution
  rw [List.map_flatMap,sum_flat_words,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    range_sum_words]
  congr 1
  apply List.map_congr_left
  intro i hi
  have h := Nat.le_of_lt_succ (List.mem_range.mp hi)
  simp only [dif_pos h]
  exact eval_pairs _ _ (Nat.add_sub_of_le h) _ _
end Q473Plus.Exact
