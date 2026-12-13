import PrepPreparedLayers
import PrepDecodeAssemble
import PrepCombinedPower
import PrepShapeMerge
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


theorem prepare (pres : IsCardinalM (ι (index M)))
    (power : CardLeM (funsM (omegaM N) K) K)
    {a : N → N → N} (da : DefFn2 N a)
    (ha : ∀ x : N, x ∈ₘ K → ∀ y : N, y ∈ₘ K → a x y ∈ₘ ω₁)
    (strong : Strong K (fun x y c : N => a x y = c)) :
    ∃ ht b rank cover, Output K ht b b rank cover := by
  obtain ⟨g,dg,range,layers,zero⟩ := prepared_layers t merge hG pres
  exact combined_output t merge D hG pres power da ha strong dg range layers zero

#print axioms prepare
end E949.Prep.Code
