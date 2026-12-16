import Mathlib

open MvPolynomial
namespace Q484.PositiveSection

variable {J σ ρ : Type*} [Fintype J] (p : J → MvPolynomial σ ℂ) (index : J → σ → ρ)

theorem eval_rename_prod (x : ρ → ℂ) :
    eval x (∏ j, rename (index j) (p j)) = ∏ j, eval (x ∘ index j) (p j) := by
  simp only [map_prod, eval_rename]

theorem totalDegree_rename_prod {D : ℕ} (h : ∀ j, (p j).totalDegree ≤ D) :
    (∏ j, rename (index j) (p j)).totalDegree ≤ Fintype.card J * D := by
  classical
  suffices ∀ s : Finset J, (∏ j ∈ s, rename (index j) (p j)).totalDegree ≤ s.card * D by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.add_mul, Nat.one_mul,
      Nat.add_comm (s.card * D)]
    exact (totalDegree_mul _ _).trans
      (Nat.add_le_add ((totalDegree_rename_le _ _).trans (h j)) ih)

theorem norm_eval_rename_prod {B : ℝ}
    (h : ∀ j, ∀ y : σ → ℂ, (∀ i, ‖y i‖ = 1) → ‖eval y (p j)‖ ≤ B)
    (x : ρ → ℂ) (hx : ∀ i, ‖x i‖ = 1) :
    ‖eval x (∏ j, rename (index j) (p j))‖ ≤ B ^ Fintype.card J := by
  rw [eval_rename_prod, norm_prod]
  calc
    _ ≤ ∏ _j : J, B := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun j _ => h j (x ∘ index j) (fun i => hx (index j i)))
    _ = _ := by simp

end Q484.PositiveSection

