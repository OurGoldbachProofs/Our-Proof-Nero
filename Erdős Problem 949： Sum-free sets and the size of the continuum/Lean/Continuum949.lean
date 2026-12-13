import CHLower
import CHUpper

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder

namespace E949
open CHStage
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- The strong cross-pair bound used in the preparatory extension,
restricted to disjoint, nonempty, finite blocks indexed by ω₁.
All finite sets and all sequences here are internal. -/
def UnboundedRanks (κ : M) (rank : M → M → M) : Prop :=
  ∀ d : M, d ∈ₘ succCardM (omegaM M) →
  ∀ f : M, IsFuncM f (succCardM (omegaM M)) (powersetM κ) →
    (∀ i : M, i ∈ₘ succCardM (omegaM M) →
      (∃ x : M, x ∈ₘ (f ⬝ₘ i)) ∧ IsFiniteM (f ⬝ₘ i)) →
    (∀ i : M, i ∈ₘ succCardM (omegaM M) →
      ∀ j : M, j ∈ₘ succCardM (omegaM M) → i ∈ₘ j →
      ∀ x : M, x ∈ₘ (f ⬝ₘ i) → ¬ x ∈ₘ (f ⬝ₘ j)) →
    ∃ i : M, i ∈ₘ succCardM (omegaM M) ∧
      ∃ j : M, j ∈ₘ succCardM (omegaM M) ∧ i ∈ₘ j ∧
      ∀ x : M, x ∈ₘ (f ⬝ₘ i) → ∀ y : M, y ∈ₘ (f ⬝ₘ j) → d ∈ₘ rank x y

/-- Section 5. The matrix in the preparatory model already fixes the continuum. -/
theorem preparatory_continuum {κ : M} (card : IsInfCardinalM κ)
    (limit : ∀ μ : M, IsInfCardinalM μ → κ ≠ succCardM μ)
    (power : CardLeM (funsM (omegaM M) κ) κ)
    {rank : M → M → M} (defRank : DefFn2 M rank)
    (countable : ∀ x, x ∈ₘ κ → ∀ y, y ∈ₘ κ → x ≠ y →
      rank x y ∈ₘ succCardM (omegaM M))
    (strong : UnboundedRanks κ rank) :
    CardEqM κ (powersetM (omegaM M)) := by
  apply continuum_eq card limit power
  apply lower card.1 (colour := fun x y d => rank x y = d) defRank
  · exact fun x hx y hy ne => ⟨rank x y,countable x hx y hy ne,rfl⟩
  · intro d hd f hf finite disj
    obtain ⟨i,hi,j,hj,hij,large⟩ := strong d hd f hf finite disj
    refine ⟨i,hi,j,hj,hij,?_⟩
    intro x hx y hy eq
    exact mem_irreflM d (eq ▸ large x hx y hy)

#print axioms preparatory_continuum
end E949
