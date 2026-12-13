import BadName

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder

namespace E949.Prep.Code

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G)
    {R : M → M → Prop}

theorem defMissing (defR : Def2 M R) :
    Def1 M (fun p => ∃ X, CardLeM X (omegaM M) ∧ ¬ ∃ q, ple ℙ q p ∧ R X q) := by
  have can : Def2 M (fun p X => ∃ q, ple ℙ q p ∧ R X q) :=
    Def2.ex_of_def3 ((Def3.of_def2_02 (def2_ple ℙ).swap).and (Def3.of_def2_12 defR))
  exact Def1.ex_of_def2 ((Def2.of_def1_right
    (Def1.of_def2_right (omegaM M) def2_cardLeM)).and can.not)

include hG in
theorem dense_below (defR : Def2 M R)
    (available : ∀ p ∈ G, ∀ X, CardLeM X (omegaM M) → ∃ q, ple ℙ q p ∧ R X q) :
    ∃ p ∈ G, ∀ u, ple ℙ u p → ∀ X, CardLeM X (omegaM M) → ∃ q, ple ℙ q u ∧ R X q := by
  have avoid : ∀ p ∈ G, ¬ ∃ X, CardLeM X (omegaM M) ∧ ¬ ∃ q, ple ℙ q p ∧ R X q := by
    rintro p hp ⟨X,hX,miss⟩
    exact miss (available p hp X hX)
  obtain ⟨p,hp,below⟩ := avoid_below ℙ hG (defMissing ℙ defR) avoid
  refine ⟨p,hp,?_⟩
  intro u hu X hX
  by_contra miss
  exact below u hu ⟨X,hX,miss⟩

#print axioms defMissing
#print axioms dense_below
end E949.Prep.Code
