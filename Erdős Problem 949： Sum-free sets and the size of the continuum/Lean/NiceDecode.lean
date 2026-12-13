import Erdos1127.Forcing.Cardinals
import CHSelect

/-! Inside the extension, decode a ground set of pairs of integers and
conditions by intersecting each vertical section with the generic filter. -/

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder

namespace E949.Nice

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G)

theorem meets_def : Def2 (ForcingExt ℙ hG) (fun K n =>
    ∃ q, q ∈ₘ mkExt ℙ hG ⟨Gdot ℙ,isPName_Gdot ℙ⟩ ∧ opairM n q ∈ₘ K) :=
  Def2.ex_of_def3 ((Def3.of_def1_2 (Def1.mem_const _)).and def3_mem_opairM)

noncomputable def decode (K : ForcingExt ℙ hG) : ForcingExt ℙ hG :=
  sepM (omegaM (ForcingExt ℙ hG)) (Def1.of_def2_left K (meets_def ℙ hG))

theorem decode_def : DefFn1 (ForcingExt ℙ hG) (decode ℙ hG) :=
  CH.fiber_def _ (meets_def ℙ hG)

theorem decode_sub (K : ForcingExt ℙ hG) : decode ℙ hG K ⊆ₘ omegaM (ForcingExt ℙ hG) :=
  sepM_sub _

theorem mem_decode {K : M} (_sub : K ⊆ₘ (omegaM M ×ₘ ℙ.P)) {n : M} (hn : n ∈ₘ omegaM M) :
    embedG ℙ hG n ∈ₘ decode ℙ hG (embedG ℙ hG K) ↔
      ∃ p, p ∈ G ∧ opairM n p ∈ₘ K := by
  have hn' : embedG ℙ hG n ∈ₘ omegaM (ForcingExt ℙ hG) := by
    rw [← embedG_omegaM ℙ hG,embedG_mem_iff]
    exact hn
  unfold decode
  rw [mem_sepM]
  constructor
  · rintro ⟨_,q,hq,hk⟩
    obtain ⟨p,hp,rfl⟩ := (mem_Gdot_iff ℙ hG q).mp hq
    rw [← embedG_opairM ℙ hG,embedG_mem_iff] at hk
    exact ⟨p,hp,hk⟩
  · rintro ⟨p,hp,hk⟩
    refine ⟨hn',embedG ℙ hG p,(mem_Gdot_iff ℙ hG _).mpr ⟨p,hp,rfl⟩,?_⟩
    rw [← embedG_opairM ℙ hG,embedG_mem_iff]
    exact hk

#print axioms decode_def
#print axioms mem_decode
end E949.Nice
