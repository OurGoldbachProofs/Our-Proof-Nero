import PrepDecodeReady
import PrepColour
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.PrepTower E949.Enc
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC] [Countable M]
    {F : M} (t : Tower F) (merge : Merge (κ F)) (D : M)
local notation "ℙ" => prodPoset (poset (κ F)) (Layer.slicePoset D (seq_regular F))
variable {G : Set M} (hG : IsGenericFilter (prodPoset (poset (κ F)) (Layer.slicePoset D (seq_regular F))) G)
local notation "N" => ForcingExt ℙ hG
local notation "ι" => embedG ℙ hG
local notation "K" => ι (κ F)
local notation "ω₁" => index (ForcingExt ℙ hG)
include t merge hG

theorem combined_output (pres : IsCardinalM (ι (index M)))
    (power : CardLeM (funsM (omegaM N) K) K)
    {a : N → N → N} (da : DefFn2 N a)
    (ha : ∀ x : N, x ∈ₘ K → ∀ y : N, y ∈ₘ K → a x y ∈ₘ ω₁)
    (strong : Strong K (fun x y c : N => a x y = c))
    {g : N → N}
    (dg : DefFn1 N g)
    (range : ∀ i : N, i ∈ₘ ι (index M) → ∀ x : N, x ∈ₘ K → ∀ y : N, y ∈ₘ K →
      g (opairM i (opairM x y)) ∈ₘ (ι (θseq F) ⬝ₘ i))
    (hit : ∀ i, i ∈ₘ index M →
      Hit K (ι (F ⬝ₘ i)) (ι (θseq F ⬝ₘ i)) (fun x y : N => g (opairM (ι i) (opairM x y))))
    (zero : Hit K ω₁ ω₁ (fun x y : N => g (opairM (emptyM N) (opairM x y)))) :
    ∃ ht b rank cover, Output K ht b b rank cover := by
  have card := combined_card t merge D hG
  have unc : omegaM N ∈ₘ K := by
    rw [← embedG_omegaM,embedG_mem_iff]
    have hi : emptyM M ∈ₘ index M :=
      indexOrd.1 _ (succCardM_spec omegaM_isCardinal).2.2.1 _ mem_omegaM_zero
    have h := appM_mem t.seq_func hi
    rw [seq_zero] at h
    exact t.card.1.1 _ h _ (succCardM_spec omegaM_isCardinal).2.2.1
  obtain ⟨ht,b,d,r,w,hs,dw,hw,late,dd,dr,allowed,leaf⟩ :=
    layers_ready t merge D hG pres dg range hit zero
  exact ⟨ht,b,assemble hs card unc (combined_lim t merge D hG) power
    da ha strong dw hw late dd dr allowed leaf⟩

#print axioms combined_output
end E949.Prep.Code


