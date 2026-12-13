import PrepProduct
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] [Countable M]
variable {P : ForcingPoset M} {G : Set M} (hG : IsGenericFilter P G)

def SplitAt (P : ForcingPoset M) (μ : M) : Prop :=
  IsRegularCardM μ ∧ ∃ (Q R : ForcingPoset M),
    Nonempty (ForcingPosetIso P (prodPoset Q R)) ∧ IsKappaCCM Q μ ∧ IsKappaClosedM R μ

theorem split_preserves {μ : M} (s : SplitAt P μ) :
    IsCardinalM (embedG P hG μ) := by
  obtain ⟨reg,Q,R,⟨e⟩,cc,cl⟩ := s
  exact (e.cardinal_iff_of_posetIso hG μ).mpr
    (prod_cc_closed_preserves_regular (e.isGenericFilter_push hG) cc cl reg
      (fun _ h => h)).1.1

theorem limit_preserved {κ : M} (ord : IsOrdinalM κ)
    (cofinal : ∀ a : M, a ∈ₘ κ → ∃ μ : M, a ∈ₘ μ ∧ μ ∈ₘ κ ∧ SplitAt P μ) :
    IsCardinalM (embedG P hG κ) := by
  refine ⟨(embedG_isOrdinalM P hG).mpr ord, ?_⟩
  intro b hb eq
  obtain ⟨a,ha,rfl⟩ := (mem_embedG_iff P hG b κ).mp hb
  obtain ⟨μ,am,mk,sp⟩ := cofinal a ha
  apply not_cardLeM_of_ord_lt (split_preserves hG sp) ((embedG_mem_iff P hG).mpr am)
  exact cardLeM_trans (cardLeM_of_subM ((embedG_subM P hG).mpr (ord.1 μ mk)))
    (cardLeM_of_cardEqM (cardEqM_symm eq))
#print axioms limit_preserved
end E949.Prep
