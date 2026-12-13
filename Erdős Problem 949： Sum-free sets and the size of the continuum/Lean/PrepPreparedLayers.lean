import PrepTowerExt
import PrepLayerValues
import PrepLayerBound
import PrepHits
import PrepDecodeReg

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.PrepTower E949.Layer
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC] [Countable M]
    {F : M} (t : Tower F) (merge : Merge (κ F))
local notation "D" => (κ F ×ₘ κ F)
local notation "ℙ" => prodPoset (poset (κ F)) (slicePoset D (seq_regular F))
variable {G : Set M} (hG : IsGenericFilter (prodPoset (poset (κ F)) (slicePoset (κ F ×ₘ κ F) (seq_regular F))) G)
local notation "N" => ForcingExt ℙ hG
local notation "ι" => embedG ℙ hG
local notation "K" => ι (κ F)
local notation "ω₁" => index (ForcingExt ℙ hG)
include t merge hG

theorem prepared_layers (pres : IsCardinalM (ι (index M))) :
    ∃ g : N → N, DefFn1 N g ∧
    (∀ i : N, i ∈ₘ ι (index M) → ∀ x : N, x ∈ₘ K → ∀ y : N, y ∈ₘ K →
      g (opairM i (opairM x y)) ∈ₘ (ι (θseq F) ⬝ₘ i)) ∧
    (∀ i, i ∈ₘ index M →
      Hit K (ι (F ⬝ₘ i)) (ι (θseq F ⬝ₘ i)) (fun x y : N => g (opairM (ι i) (opairM x y)))) ∧
    Hit K ω₁ ω₁ (fun x y : N => g (opairM (emptyM N) (opairM x y))) := by
  have dom : index M ⊆ₘ domM (θseq F) := by
    rw [domM_eq_of_isFuncM t.seq_func]
    exact subM_refl _
  obtain ⟨f,_,hf⟩ := generic_function (poset (κ F)) D (seq_regular F) hG t.seq_ran dom
  refine ⟨fun z : N => f ⬝ₘ z,DefFn2.fix_left defFn2_appM f,
    values_ext _ _ _ hG t.seq_ran dom hf,?_,?_⟩
  · intro i hi
    have card := (combined_reg t merge D hG hi).1
    apply hits _ _ _ hG t.seq_ran dom hf hi card
    intro p hp
    exact embed_lt ℙ hG (endpoints_lt _ _ _ hi (hG.sub_P _ hp))
      ((t.stage_inf hi).1.1.1 _ (t.seq_lt hi)) card.1
  · have hi : emptyM M ∈ₘ index M :=
      indexOrd.1 _ (succCardM_spec omegaM_isCardinal).2.2.1 _ mem_omegaM_zero
    have card : IsInfCardinalM (ι (index M)) := by
      rw [index_abs ℙ hG pres]
      exact (succCardM_isRegular ⟨omegaM_isCardinal,subM_refl _⟩).1
    have zero := hits _ _ _ hG t.seq_ran dom hf hi card (by
      intro p hp
      exact embed_lt ℙ hG (endpoints_lt _ _ _ hi (hG.sub_P _ hp))
        (by rw [seq_zero]; exact subM_refl _) pres)
    rw [seq_zero,index_abs ℙ hG pres,embedG_emptyM] at zero
    exact zero
#print axioms prepared_layers
end E949.Prep.Code


