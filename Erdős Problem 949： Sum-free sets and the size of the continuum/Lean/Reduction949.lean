import Internal949
import Erdos1127.Constructible.CH
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder
namespace E949

theorem positive_of_internal_CH
    (solve : ∀ (N : Type) [L_ZFC.Structure N] [N ⊨ ZFC], N ⊨ CH_sentence →
      ∀ F : CompleteOrderedFieldM N, questionM F.R F.add)
    (con : Consistent ZFC) : Consistent (insert sentence949 ZFC) := by
  obtain ⟨M⟩ := Constructible.CH_consistent con
  have hz : M ⊨ ZFC := by
    rw [Theory.model_iff]
    intro φ h
    exact Theory.realize_sentence_of_mem (insert CH_sentence ZFC) (Set.mem_insert_of_mem _ h)
  have hc : M ⊨ CH_sentence :=
    Theory.realize_sentence_of_mem (insert CH_sentence ZFC) (Set.mem_insert _ _)
  have hp : M ⊨ sentence949 := models949.mpr (solve M hc)
  have hi : M ⊨ insert sentence949 ZFC := by
    rw [Theory.model_iff]
    intro φ h
    rcases h with rfl | h
    · exact hp
    · exact Theory.realize_sentence_of_mem ZFC h
  exact consistent_of_model _ M

theorem negative_of_internal_hit {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC] [Nonempty N]
    (F : CompleteOrderedFieldM N) (S : N) (hs : ∀ x : N, x ∈ₘ S → x ∈ₘ F.R)
    (free : ∀ x ∈ carrier F S, ∀ y ∈ carrier F S, x+y ∉ carrier F S)
    (hit : ∀ A : N, (∀ x : N, x ∈ₘ A → x ∈ₘ F.R) → CardEqM A F.R →
      (∀ x ∈ carrier F A, x ∉ carrier F S) →
      ∃ x ∈ carrier F A, ∃ y ∈ carrier F A, x+y ∈ carrier F S) :
    Consistent (insert sentence949.not ZFC) := by
  have hn : ¬ (N ⊨ sentence949) := by
    intro yes
    obtain ⟨A,ha,hc,hd,hh⟩ := (inside F).mp (models949.mp yes F) S hs free
    obtain ⟨x,hx,y,hy,h⟩ := hit A ha hc hd
    exact hh x hx y hy h
  have hi : N ⊨ insert sentence949.not ZFC := by
    rw [Theory.model_iff]
    intro φ h
    rcases h with rfl | h
    · simpa using hn
    · exact Theory.realize_sentence_of_mem ZFC h
  exact consistent_of_model _ N

#print axioms positive_of_internal_CH
#print axioms negative_of_internal_hit
end E949
