import NiceDecode
import NiceCount
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder

namespace E949.Nice
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G)

/-- A countable ground list whose positive predictions recover a given real. -/
def HasLists : Prop :=
  ∀ A : ForcingExt ℙ hG, A ⊆ₘ omegaM (ForcingExt ℙ hG) →
    ∃ K : M, K ⊆ₘ (omegaM M ×ₘ ℙ.P) ∧ CardLeM K (omegaM M) ∧
      ∀ n : M, n ∈ₘ omegaM M →
        (embedG ℙ hG n ∈ₘ A ↔ ∃ p : M, p ∈ G ∧ opairM n p ∈ₘ K)

theorem cover_of_lists (lists : HasLists ℙ hG) :
    ∀ A : ForcingExt ℙ hG, A ⊆ₘ omegaM (ForcingExt ℙ hG) →
      ∃ K : M, K ∈ₘ names ℙ ∧ decode ℙ hG (embedG ℙ hG K) = A := by
  intro A ha
  obtain ⟨K,sub,small,spec⟩ := lists A ha
  refine ⟨K,CHStage.mem_smallSub.mpr ⟨sub,small⟩,?_⟩
  apply extM
  intro x
  by_cases hx : x ∈ₘ omegaM (ForcingExt ℙ hG)
  · rw [← embedG_omegaM ℙ hG] at hx
    obtain ⟨n,hn,rfl⟩ := (mem_embedG_iff ℙ hG _ _).mp hx
    exact (mem_decode ℙ hG sub hn).trans (spec n hn).symm
  · exact ⟨fun h => (hx (decode_sub ℙ hG _ _ h)).elim,
      fun h => (hx (ha _ h)).elim⟩

theorem lists_bound (lists : HasLists ℙ hG) {κ : M} (hκ : IsInfCardinalM κ)
    (hp : CardLeM ℙ.P κ) (power : CardLeM (funsM (omegaM M) κ) κ) :
    CardLeM (powersetM (omegaM (ForcingExt ℙ hG))) (embedG ℙ hG κ) :=
  continuum_bound ℙ hG hκ hp power (decode_def ℙ hG) (cover_of_lists ℙ hG lists)

theorem forces_bit_def (τ : M) :
    Def2 M (fun n p => ForcesMem ℙ p (checkM ℙ n) τ) := by
  have base := Def2.of_def3_third τ (def3_forcesMem ℙ)
  apply Def2.iff_of_equiv (R := fun n p => ∃ x, checkM ℙ n = x ∧ ForcesMem ℙ p x τ)
  · intro n p; simp
  · exact Def2.ex_of_def3 ((Def3.of_def2_02 (defFn1_checkM ℙ)).and (Def3.of_def2_12 base))

#print axioms cover_of_lists
#print axioms lists_bound
#print axioms forces_bit_def
end E949.Nice
