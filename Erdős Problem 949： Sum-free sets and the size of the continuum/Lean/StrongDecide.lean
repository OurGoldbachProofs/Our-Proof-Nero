import StrongDisjoint
import BadName
import PrepFinite

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] [Countable M]
    (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G)

omit [Countable M] in
theorem lift_card_le {X Y : M} (h : CardLeM X Y) :
    CardLeM (embedG ℙ hG X) (embedG ℙ hG Y) := by
  obtain ⟨f,hf,inj⟩ := h
  refine ⟨_,(embedG_isFuncM ℙ hG).mpr hf,?_⟩
  intro a ha b hb he
  obtain ⟨x,hx,rfl⟩ := (mem_embedG_iff ℙ hG _ _).mp ha
  obtain ⟨y,hy,rfl⟩ := (mem_embedG_iff ℙ hG _ _).mp hb
  rw [embedG_appM ℙ hG hf hx,embedG_appM ℙ hG hf hy] at he
  exact congrArg _ (inj _ hx _ hy ((embedG_inj ℙ hG).mp he))

theorem strong_decide (τ : PName ℙ) (κ : M)
    (hω : embedG ℙ hG (succCardM (omegaM M)) = succCardM (omegaM (ForcingExt ℙ hG)))
    (hf : IsFuncM (mkExt ℙ hG τ) (succCardM (omegaM (ForcingExt ℙ hG))) (powersetM (embedG ℙ hG κ)))
    (hfin : ∀ i : ForcingExt ℙ hG, i ∈ₘ succCardM (omegaM (ForcingExt ℙ hG)) →
      (∃ x, x ∈ₘ (mkExt ℙ hG τ ⬝ₘ i)) ∧ IsFiniteM (mkExt ℙ hG τ ⬝ₘ i))
    (hdis : ∀ i : ForcingExt ℙ hG, i ∈ₘ succCardM (omegaM (ForcingExt ℙ hG)) →
      ∀ j : ForcingExt ℙ hG, j ∈ₘ succCardM (omegaM (ForcingExt ℙ hG)) → i ∈ₘ j →
      ∀ x, x ∈ₘ (mkExt ℙ hG τ ⬝ₘ i) → ¬ x ∈ₘ (mkExt ℙ hG τ ⬝ₘ j))
    {X p : M} (hX : CardLeM X (omegaM M)) (hp : p ∈ G) :
    ∃ q ∈ G, ple ℙ q p ∧ ∃ i : M, i ∈ₘ succCardM (omegaM M) ∧
      ∃ B : M, B ∈ₘ finSubM κ ∧ (∃ x : M, x ∈ₘ B) ∧
        (∀ x : M, x ∈ₘ B → ¬ x ∈ₘ X) ∧ chosen ℙ τ q (opairM i B) := by
  have small := lift_card_le ℙ hG hX
  rw [embedG_omegaM] at small
  obtain ⟨i,hi,avoid⟩ := strong_disjoint (f := mkExt ℙ hG τ) (fun i hi => (hfin i hi).2) hdis small
  have hi' := hi
  rw [← hω] at hi'
  obtain ⟨j,hj,rfl⟩ := (mem_embedG_iff ℙ hG _ _).mp hi'
  obtain ⟨⟨a,ha⟩,fin⟩ := hfin _ hi
  have hb := mem_finSubM.mpr ⟨mem_powersetM.mp (appM_mem hf hi),fin⟩
  rw [← fin_abs ℙ hG κ] at hb
  obtain ⟨B,hB,eq⟩ := (mem_embedG_iff ℙ hG _ _).mp hb
  have pair := opairM_appM_mem hf hi
  rw [eq,← embedG_opairM] at pair
  obtain ⟨r,hr,force⟩ := (mkExt_mem_iff ℙ hG
    ⟨checkM ℙ (opairM j B),isPName_checkM ℙ _⟩ τ).mp pair
  obtain ⟨q,hq,qp,qr⟩ := hG.compat hp hr
  rw [eq] at ha avoid
  obtain ⟨x,hx,_⟩ := (mem_embedG_iff ℙ hG _ _).mp ha
  exact ⟨q,hq,qp,j,hj,B,hB,⟨x,hx⟩,
    fun y hy h => avoid _ ((embedG_mem_iff ℙ hG).mpr hy) ((embedG_mem_iff ℙ hG).mpr h),
    forcesMem_le ℙ qr force⟩

#print axioms strong_decide
end E949.Prep
