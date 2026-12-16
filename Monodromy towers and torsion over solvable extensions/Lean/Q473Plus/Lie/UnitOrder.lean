import Mathlib
namespace Q473Plus.Lie.Nearby
open Matrix
variable {V F J I : Type} [CommRing V] [Field F] [Algebra V F]
    [Fintype I] [DecidableEq I] {s : J → ℕ}
    (D : ∀ i, Fin (s i) → Fin (s i) → Matrix I I F)

def unitsFamily (q : Σ i, Fin (s i) × Fin (s i)) := D q.1 q.2.1 q.2.2

theorem units_mem (i : J) (a b : Fin (s i)) :
    D i a b ∈ Submodule.span V (Set.range (unitsFamily D)) :=
  Submodule.subset_span ⟨⟨i,a,b⟩,rfl⟩

theorem units_one [Fintype J] (diag : (∑ i, ∑ a, D i a a) = 1) :
    (1 : Matrix I I F) ∈ Submodule.span V (Set.range (unitsFamily D)) := by
  rw [← diag]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun a _ => units_mem D i a a

theorem units_closed
    (mul : ∀ i a b c, D i a b * D i b c = D i a c)
    (off : ∀ i j, i ≠ j → ∀ a b c e, D i a b * D j c e = 0)
    (cross : ∀ i a b c e, b ≠ c → D i a b * D i c e = 0)
    (A : Matrix I I F) (ha : A ∈ Submodule.span V (Set.range (unitsFamily D)))
    (B : Matrix I I F) (hb : B ∈ Submodule.span V (Set.range (unitsFamily D))) :
    A * B ∈ Submodule.span V (Set.range (unitsFamily D)) := by
  induction ha using Submodule.span_induction with
  | zero => simp
  | add X Y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c X _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  | mem X hx =>
    obtain ⟨⟨i,a,b⟩,rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | zero => simp
    | add X Y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c X _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
    | mem Y hy =>
      obtain ⟨⟨j,c,e⟩,rfl⟩ := hy
      change D i a b * D j c e ∈ _
      by_cases h : i = j
      · subst j
        by_cases he : b = c
        · subst c
          rw [mul]
          exact units_mem D _ _ _
        rw [cross i a b c e he]
        exact Submodule.zero_mem _
      rw [off i j h]
      exact Submodule.zero_mem _
end Q473Plus.Lie.Nearby
