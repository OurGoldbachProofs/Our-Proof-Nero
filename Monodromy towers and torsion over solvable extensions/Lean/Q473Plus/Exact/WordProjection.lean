import Q473Plus.Exact.WordPowers
namespace Q473Plus.Exact
open Q473Plus.Lie
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A]
    [Module ℤ_[p] A]

def rightBracket (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A) (x y : A) : List DynkinLetter → A
  | [] => 0
  | [a] => a.eval x y
  | a :: b :: l => B (a.eval x y) (rightBracket B x y (b :: l))

theorem bracket_suffix (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A) (x y : A)
    (l : List DynkinLetter) (a b : DynkinLetter) :
    rightBracket B x y (l ++ [a,b]) =
      nested B (a.eval x y) (b.eval x y) (l.map (DynkinLetter.eval x y)) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.cons_append,List.map_cons,nested,← ih]
    cases l <;> rfl

theorem block_suffix {n : ℕ} (w : BlockWord n) (hn : 3 ≤ n) :
    ∃ (l : List DynkinLetter) (a b : DynkinLetter), w.letters = l ++ [a,b] := by
  have h := w.length
  have hr := List.length_reverse (as := w.letters)
  generalize e : w.letters.reverse = t at hr
  have he := congrArg List.reverse e
  rw [List.reverse_reverse] at he
  cases t with
  | nil => simp at hr;omega
  | cons b t =>
    cases t with
    | nil => simp at hr;omega
    | cons a l => exact ⟨l.reverse,a,b,by simpa using he⟩

theorem project_block {n k : ℕ} (w : BlockWord n) (hn : 3 ≤ n) (hk : 0 < k) (le : k ≤ n) :
    ∃ t : DynkinTerm n, ∀ (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A) (x y : A),
      t.value B x y = ((n : ℚ_[p]) * k * (w.blocks.map Nat.factorial).prod)⁻¹ •
        rightBracket B x y w.letters := by
  obtain ⟨l,a,b,e⟩ := block_suffix w hn
  have len := w.length
  rw [e,List.length_append] at len
  refine ⟨⟨a,b,l,w.blocks,k,w.weight,len,hk,le,hn⟩,?_⟩
  intro B x y
  simp only [DynkinTerm.value,DynkinTerm.denominator,Nat.cast_mul,e,bracket_suffix]
end Q473Plus.Exact
