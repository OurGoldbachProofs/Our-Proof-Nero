import Internal949
import Erdos1127.Constructible.CH

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal Erdos1127.Constructible
open scoped FirstOrder

namespace E949
variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]

/-- Under internal CH each internal complete ordered field has size ℵ₁. -/
theorem field_CH (F : CompleteOrderedFieldM N) (ch : N ⊨ CH_sentence) :
    CardEqM F.R (succCardM (omegaM N)) :=
  cardEqM_trans (cardEqM_R_powerset_omega F) (models_CH_iff.mp ch)

/-- The internal successor-cardinal gap leaves only countably many elements. -/
theorem field_countable_of_lt (F : CompleteOrderedFieldM N) (ch : N ⊨ CH_sentence)
    {X : N} (lt : CardLtM X F.R) : CardLeM X (omegaM N) := by
  have hsc := succCardM_spec (M := N) omegaM_isCardinal
  have hlt := cardM_lt_iff.mpr lt
  rw [cardM_eq_iff.mpr (field_CH F ch), cardM_eq_self hsc.1] at hlt
  exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq X)))
    (cardLeM_of_subM (hsc.2.2.2 _ hlt (cardM_isCardinal X)))

theorem field_countable (F : CompleteOrderedFieldM N) (ch : N ⊨ CH_sentence)
    {X : N} (sub : X ⊆ₘ F.R) (small : ¬ CardEqM X F.R) : CardLeM X (omegaM N) :=
  field_countable_of_lt F ch ⟨cardLeM_of_subM sub, small⟩

/-- If an internal sum-free set defeats the desired conclusion, every
internal good subset is internally countable. -/
theorem good_countable (F : CompleteOrderedFieldM N) (ch : N ⊨ CH_sentence)
    (S : N)
    (noGood : ¬ ∃ A : N, (∀ x : N, x ∈ₘ A → x ∈ₘ F.R) ∧ CardEqM A F.R ∧
      (∀ x ∈ carrier F A, x ∉ carrier F S) ∧
      ∀ x ∈ carrier F A, ∀ y ∈ carrier F A, x+y ∉ carrier F S)
    {X : N} (sub : X ⊆ₘ F.R)
    (disj : ∀ x ∈ carrier F X, x ∉ carrier F S)
    (sum : ∀ x ∈ carrier F X, ∀ y ∈ carrier F X, x+y ∉ carrier F S) :
    CardLeM X (omegaM N) :=
  field_countable F ch sub (fun eq => noGood ⟨X,sub,eq,disj,sum⟩)

theorem outside_countable (F : CompleteOrderedFieldM N) {X : N}
    (small : CardLeM X (omegaM N)) : ∃ x : ElemM F, x ∉ carrier F X := by
  obtain ⟨x,_,_,hx⟩ := exists_mem_openIntervalM_not_mem F (a := 0) (b := 1) zero_lt_one small
  exact ⟨x,hx⟩

#print axioms field_CH
#print axioms field_countable_of_lt
#print axioms good_countable
#print axioms outside_countable
end E949
