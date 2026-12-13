import PrepDecodeReg
import PrepDecodePair
import PrepDecodeLift
import PrepLate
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

theorem layers_ready (pres : IsCardinalM (ι (index M))) {g : N → N}
    (dg : DefFn1 N g)
    (range : ∀ i : N, i ∈ₘ ι (index M) → ∀ x : N, x ∈ₘ K → ∀ y : N, y ∈ₘ K →
      g (opairM i (opairM x y)) ∈ₘ (ι (θseq F) ⬝ₘ i))
    (hit : ∀ i, i ∈ₘ index M →
      Hit K (ι (F ⬝ₘ i)) (ι (θseq F ⬝ₘ i)) (fun x y : N => g (opairM (ι i) (opairM x y))))
    (zero : Hit K ω₁ ω₁ (fun x y : N => g (opairM (emptyM N) (opairM x y)))) :
    ∃ (ht b d r : N → N) (w : N → N → N),
      Double.HeightSpec K ht b b ∧ DefFn2 N w ∧
      (∀ x : N, x ∈ₘ K → ∀ y : N, y ∈ₘ K → w x y ∈ₘ ω₁) ∧
      Late K (fun x y c : N => w x y = c) ∧
      DefFn1 N d ∧ DefFn1 N r ∧
      (∀ i : N, i ∈ₘ ω₁ → ∀ x : N, x ∈ₘ K → ∀ y : N, y ∈ₘ K →
        d (opairM i (opairM x y)) ∈ₘ ω₁ ∧
        CardLeM (r (opairM i (opairM x y))) (omegaM N)) ∧ LeafHit K ht d r := by
  have card := combined_card t merge D hG
  obtain ⟨h,hs⟩ := Double.tower_height ℙ hG t pres card
  have hr := range
  rw [index_abs ℙ hG pres] at hr
  obtain ⟨d,r,dd,dr,allowed,leaf⟩ := decode_pair hs card.1 (t.ext_large ℙ hG pres) dg hr (by
    intro j hj
    rw [← index_abs ℙ hG pres] at hj
    obtain ⟨i,hi,rfl⟩ := (mem_embedG_iff ℙ hG _ _).mp hj
    refine ⟨_,(embedG_mem_iff ℙ hG).mpr (t.next hi),combined_reg t merge D hG hi,?_⟩
    rw [embedG_appM ℙ hG t.seq_func hi]
    exact hit i hi)
  have df : DefFn2 N (fun x y : N => g (opairM (emptyM N) (opairM x y))) :=
    fn₂ (((defFn1_fstM.comp2 defFn1_sndM defFn2_opairM).comp
      (DefFn2.fix_left defFn2_opairM (emptyM N))).comp dg)
  refine ⟨_,_,d,r,fun x y : N => g (opairM (emptyM N) (opairM y x)),hs,?_,?_,
    late_of_hit zero df,dd,dr,allowed,leaf⟩
  · exact fn₂ (((defFn1_sndM.comp2 defFn1_fstM defFn2_opairM).comp
      (DefFn2.fix_left defFn2_opairM (emptyM N))).comp dg)
  · intro x hx y hy
    have hi : emptyM M ∈ₘ index M :=
      indexOrd.1 _ (succCardM_spec omegaM_isCardinal).2.2.1 _ mem_omegaM_zero
    have h0 := range _ ((embedG_mem_iff ℙ hG).mpr hi) y hy x hx
    rw [embedG_appM ℙ hG t.seq_func hi,seq_zero,index_abs ℙ hG pres,embedG_emptyM] at h0
    exact h0

#print axioms layers_ready
end E949.Prep.Code


