import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Q484.CompareFull

variable {T Ξ Ω A : Type} [Monoid A]

theorem expandWord (Z : Ξ → A) (z : Ω → A) (w : List Ξ) (expand : Ξ → List Ω)
    {k : ℕ} (h : ∀ a ∈ w, (expand a).length ≤ k ∧ Z a = ((expand a).map z).prod) :
    (w.flatMap expand).length ≤ k * w.length ∧
    (w.map Z).prod = ((w.flatMap expand).map z).prod := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨ha,hz⟩ := h a (by simp)
    obtain ⟨hw,he⟩ := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons,
      List.prod_cons, List.map_append, List.prod_append]
    refine ⟨?_, by rw [hz, he]⟩
    rw [Nat.mul_succ, Nat.add_comm (k * w.length)]
    exact Nat.add_le_add ha hw

variable (Z : Ξ → A) (z : Ω → A) (digits : T → ℤ → List Ξ)
  (expand : T → Ξ → List Ω) {k : ℕ}
  (hlen : ∀ t u, (digits t u).length ≤ k * (3 * 2^k))
  (hexp : ∀ t u a, a ∈ digits t u →
    (expand t a).length ≤ k ∧ Z a = ((expand t a).map z).prod)
  (u : T → ℕ → ℤ)

include hlen hexp in
theorem expandDigits :
    let single := fun t j => (digits t (u t j)).flatMap (expand t)
    (∀ t j, (single t j).length ≤ k * (k * (3 * 2^k))) ∧
    (fun t j => ((digits t (u t j)).map Z).prod) =
      (fun t j => ((single t j).map z).prod) := by
  intro single
  constructor
  · intro t j
    exact (expandWord Z z _ _ (hexp t (u t j))).1.trans
      (Nat.mul_le_mul_left k (hlen t (u t j)))
  · funext t j
    exact (expandWord Z z _ _ (hexp t (u t j))).2

include hexp in
theorem expandDigitsSum {R : Type} [AddCommMonoid A] [SMul R A]
    (indices : Finset ℕ) (v : T → ℕ → R) (C : T → A) :
    let single := fun t j => (digits t (u t j)).flatMap (expand t)
    ((fun t => ∑ j ∈ indices, v t j • ((digits t (u t j)).map Z).prod) + C) =
    ((fun t => ∑ j ∈ indices, v t j • ((single t j).map z).prod) + C) := by
  intro single
  apply congrArg (· + C)
  funext t
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (v t j • ·) (expandWord Z z _ _ (hexp t (u t j))).2

end Q484.CompareFull
