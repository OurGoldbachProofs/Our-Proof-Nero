import PrepAvoid
import PrepStrong
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem strong_disjoint {f X : M}
    (fin : ∀ i, i ∈ₘ succCardM (omegaM M) → IsFiniteM (f ⬝ₘ i))
    (dis : ∀ i, i ∈ₘ succCardM (omegaM M) →
      ∀ j, j ∈ₘ succCardM (omegaM M) → i ∈ₘ j →
      ∀ x, x ∈ₘ (f ⬝ₘ i) → ¬ x ∈ₘ (f ⬝ₘ j))
    (small : CardLeM X (omegaM M)) :
    ∃ i, i ∈ₘ succCardM (omegaM M) ∧ ∀ a, a ∈ₘ (f ⬝ₘ i) → ¬ a ∈ₘ X := by
  have hs := succCardM_spec (M := M) omegaM_isCardinal
  refine avoid_one (DefFn2.fix_left defFn2_appM f) ⟨fin,?_⟩
    (fun h => not_cardLeM_of_ord_lt hs.1 hs.2.2.1 (cardLeM_trans h small))
  intro i j hi hj ne x hx hy
  rcases ord_trichotomy (isOrdinalM_mem hs.1.1 hi) (isOrdinalM_mem hs.1.1 hj) with lt|eq|gt
  · exact dis i hi j hj lt x hx hy
  · exact ne eq
  · exact dis j hj i hi gt x hy hx

#print axioms strong_disjoint
end E949.Prep
