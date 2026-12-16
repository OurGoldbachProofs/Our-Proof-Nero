import Q473Plus.Exact.SignedDynkin
namespace Q473Plus.Exact
open Finset
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A]

structure BlockWord (n : ℕ) where
  letters : List DynkinLetter
  blocks : List ℕ
  length : letters.length = n
  weight : blocks.sum = n

def BlockWord.join {n m : ℕ} (u : BlockWord n) (v : BlockWord m) : BlockWord (n+m) :=
  ⟨u.letters ++ v.letters,u.blocks ++ v.blocks,by simp [u.length,v.length],
    by simp [u.weight,v.weight]⟩

noncomputable def BlockWord.eval (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] A]
    {n : ℕ} (x y : A) (w : BlockWord n) : A :=
  ((w.blocks.map Nat.factorial).prod : ℚ_[p])⁻¹ • (w.letters.map (DynkinLetter.eval x y)).prod

theorem BlockWord.eval_join {n m : ℕ} (x y : A) (u : BlockWord n) (v : BlockWord m) :
    BlockWord.eval p x y (u.join v) = BlockWord.eval p x y u * BlockWord.eval p x y v := by
  simp only [eval,join,List.map_append,List.prod_append,Nat.cast_mul,mul_inv,
    mul_smul,smul_mul_assoc,mul_smul_comm]
  exact smul_comm _ _ _

def wordSum (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] A] (n : ℕ) (f : A → A → A) : Prop :=
  ∃ w : List (BlockWord n), ∀ x y, f x y = (w.map (BlockWord.eval p x y)).sum

theorem word_zero (n : ℕ) : wordSum p n (fun _ _ : A => 0) :=
  ⟨[],fun _ _ => rfl⟩

theorem word_add {n : ℕ} {f g : A → A → A} (hf : wordSum p n f) (hg : wordSum p n g) :
    wordSum p n (fun x y => f x y + g x y) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  exact ⟨u++v,fun x y => by simp only [hu,hv,List.map_append,List.sum_append]⟩

theorem word_mul {n m : ℕ} {f g : A → A → A} (hf : wordSum p n f) (hg : wordSum p m g) :
    wordSum p (n+m) (fun x y => f x y * g x y) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  refine ⟨u.flatMap fun a => v.map (BlockWord.join a),fun x y => ?_⟩
  simp only [hu,hv]
  clear hu hv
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

theorem word_exp (l : DynkinLetter) (n : ℕ) :
    wordSum p n (fun x y : A => expCoeffs p (l.eval x y) n) := by
  refine ⟨[⟨List.replicate n l,[n],by simp,by simp⟩],fun x y => ?_⟩
  simp [BlockWord.eval,expCoeffs,List.prod_replicate]
end Q473Plus.Exact
