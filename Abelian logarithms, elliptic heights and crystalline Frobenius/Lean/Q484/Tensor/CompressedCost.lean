import Q484.Tensor.CompressedFactors

namespace Q484.Tensor
open Q484.Compression

variable {X Y A I Λ Ξ S : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]

private theorem listCostMono {α : Type} (xs : List α) (f g : α → ℕ)
    (h : ∀ x, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x) ih

private theorem listCostCap {α : Type} (xs : List α) (f : α → ℕ) (b : ℕ)
    (h : ∀ x ∈ xs, f x ≤ b) : (xs.map f).sum ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (xs.length * b)]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

noncomputable def digitCost (gap : ℕ) (digit : Λ → List Ξ)
    (E : Ξ → Matrix X X ℂ) (cost : Ξ → ℕ) (l : Λ) : ℕ :=
  ((digit l).map fun j => (E j).rank).sum +
    ((if (digit l).isEmpty then gap else 0) + ((digit l).map cost).sum)

/-- The empty digit and the empty outer word each incur a projection loss
at their own level. The station correction is charged only once. -/
theorem compressedCost {ρ : ℕ}
    (i : Matrix ((Y × A) × I) X ℂ) (p : Matrix X ((Y × A) × I) ℂ)
    (V : Λ → Matrix X X ℂ) (M : Ξ → A → Matrix Y Y ℂ)
    (digit : Λ → List Ξ) (E : Ξ → Matrix X X ℂ) (cost : Ξ → ℕ)
    (terms : S → List (ℂ × List Λ)) (C : S → Matrix X X ℂ)
    (hletter : ∀ l, (i * V l * p - repeatedBlock I (Matrix.blockDiagonal
      (fun a => ((digit l).map fun j => M j a).prod))).rank ≤
      ((digit l).map fun j => (E j).rank).sum +
        ((if (digit l).isEmpty then Fintype.card ((Y × A) × I) - Fintype.card X else 0) +
          ((digit l).map cost).sum))
    (hbudget : ∀ a, (C a).rank + (((terms a).map fun t => if t.2.isEmpty then
        Fintype.card ((Y × A) × I) - Fintype.card X else 0).sum +
      ((terms a).map fun t => (t.2.map (digitCost
        (Fintype.card ((Y × A) × I) - Fintype.card X) digit E cost)).sum).sum) ≤ ρ) :
    ∀ a, (C a).rank + (((terms a).map fun t => if t.2.isEmpty then
        Fintype.card ((Y × A) × I) - Fintype.card X else 0).sum +
      ((terms a).map fun t => (t.2.map fun l =>
        (i * V l * p - repeatedBlock I (Matrix.blockDiagonal
          (fun a => ((digit l).map fun j => M j a).prod))).rank).sum).sum) ≤ ρ := by
  intro a
  refine le_trans (Nat.add_le_add_left ?_ _) (hbudget a)
  refine Nat.add_le_add_left ?_ _
  exact listCostMono _ _ _ fun t => listCostMono _ _ _ hletter

theorem compressedCostBudget {ρ : ℕ} (gap : ℕ) (digit : Λ → List Ξ)
    (E : Ξ → Matrix X X ℂ) (cost : Ξ → ℕ)
    (terms : S → List (ℂ × List Λ)) (C : S → Matrix X X ℂ)
    (r n w u e c : ℕ) (hC : ∀ a, (C a).rank ≤ r)
    (hn : ∀ a, (terms a).length ≤ n)
    (hw : ∀ a, ∀ t ∈ terms a, t.2.length ≤ w)
    (hu : ∀ l, (digit l).length ≤ u)
    (he : ∀ l, ∀ j ∈ digit l, (E j).rank ≤ e)
    (hc : ∀ l, ∀ j ∈ digit l, cost j ≤ c)
    (hb : r + (n * gap + n * (w * (u * e + (gap + u * c)))) ≤ ρ) :
    ∀ a, (C a).rank + (((terms a).map fun t => if t.2.isEmpty then gap else 0).sum +
      ((terms a).map fun t => (t.2.map (digitCost gap digit E cost)).sum).sum) ≤ ρ := by
  have hd (l : Λ) : digitCost gap digit E cost l ≤ u * e + (gap + u * c) := by
    unfold digitCost
    refine Nat.add_le_add ((listCostCap _ _ e (he l)).trans (Nat.mul_le_mul_right _ (hu l)))
      (Nat.add_le_add ?_ ((listCostCap _ _ c (hc l)).trans (Nat.mul_le_mul_right _ (hu l))))
    split <;> omega
  intro a
  refine le_trans (Nat.add_le_add (hC a) (Nat.add_le_add ?_ ?_)) hb
  · refine (listCostCap _ _ gap ?_).trans (Nat.mul_le_mul_right _ (hn a))
    intro t _
    split <;> omega
  · refine (listCostCap _ _ _ ?_).trans (Nat.mul_le_mul_right _ (hn a))
    intro t ht
    exact (listCostCap _ _ _ (fun l _ => hd l)).trans (Nat.mul_le_mul_right _ (hw a t ht))

end Q484.Tensor
