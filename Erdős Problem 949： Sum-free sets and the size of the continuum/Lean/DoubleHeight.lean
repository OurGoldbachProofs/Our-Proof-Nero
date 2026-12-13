import PrepTowerLift

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
open E949.PrepTower

namespace E949.Double
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

structure HeightSpec (K : M) (height b low : M → M) : Prop where
  defHeight : DefFn1 M height
  defLow : DefFn1 M low
  defB : DefFn1 M b
  hB : ∀ i, i ∈ₘ index M → b i ∈ₘ K
  tail : ∀ χ, χ ∈ₘ K → ∃ m, m ∈ₘ index M ∧
    ∀ i, i ∈ₘ index M → m ∈ₘ i → χ ⊆ₘ b i
  small : ∀ i, i ∈ₘ index M → ¬ CardLeM K (low i)
  high : ∀ i, i ∈ₘ index M → ∀ a, a ∈ₘ K → ¬ a ∈ₘ low i → i ∈ₘ height a
  heightMem : ∀ a, a ∈ₘ K → height a ∈ₘ index M
  positive : ∀ a, a ∈ₘ K → ∃ z, z ∈ₘ height a

theorem tower_tail (P : ForcingPoset M) {G : Set M} (hG : IsGenericFilter P G)
    {F : M} (t : Tower F) (pres : IsCardinalM (embedG P hG (index M))) :
    ∀ χ, χ ∈ₘ embedG P hG (κ F) → ∃ m, m ∈ₘ index (ForcingExt P hG) ∧
      ∀ i, i ∈ₘ index (ForcingExt P hG) → m ∈ₘ i → χ ⊆ₘ (embedG P hG (θseq F) ⬝ₘ i) := by
  rw [← index_abs P hG pres]
  intro χ hχ
  obtain ⟨x,hx,rfl⟩ := (mem_embedG_iff P hG _ _).mp hχ
  obtain ⟨m,hm,h⟩ := t.union_iff.mp hx
  refine ⟨_,(embedG_mem_iff P hG).mpr hm,?_⟩
  intro i hi hmi
  obtain ⟨j,hj,rfl⟩ := (mem_embedG_iff P hG _ _).mp hi
  rw [embedG_appM P hG t.seq_func hj,embedG_subM,seq_app F hj]
  exact subM_trans ((t.at_card hm).1.1 _ h)
    ((thetaCard _).1.1 _ (t.increasing hj ((embedG_mem_iff P hG).mp hmi)))

theorem tower_height_for (P : ForcingPoset M) {G : Set M} (hG : IsGenericFilter P G)
    {F : M} (t : Tower F) (pres : IsCardinalM (embedG P hG (index M)))
    (card : IsCardinalM (embedG P hG (κ F))) 
    {h : M} (func : IsFuncM h (κ F) (index M))
    (hx : ∀ x, x ∈ₘ κ F → (∃ a, a ∈ₘ (h ⬝ₘ x)) ∧
        ∀ i, i ∈ₘ index M → (h ⬝ₘ x) ⊆ₘ i → x ∈ₘ (θseq F ⬝ₘ i)) :
    HeightSpec (embedG P hG (κ F)) (fun a => embedG P hG h ⬝ₘ a)
      (fun i => embedG P hG (θseq F) ⬝ₘ i) (fun i => embedG P hG (θseq F) ⬝ₘ i) := by
  obtain ⟨hf,pos,bound⟩ := t.lift_height P hG pres func hx
  refine ⟨DefFn2.fix_left defFn2_appM (embedG P hG h),DefFn2.fix_left defFn2_appM _,
    DefFn2.fix_left defFn2_appM _,fun i hi => (bound i hi).1,
    tower_tail P hG t pres,fun i hi => not_cardLeM_of_ord_lt card (bound i hi).1,
    ?_,fun a ha => appM_mem hf ha,pos⟩
  intro i hi a ha hn
  have ho := isOrdinalM_mem indexOrd (appM_mem hf ha)
  rcases ord_trichotomy ho (isOrdinalM_mem indexOrd hi) with lt|eq|gt
  · exact False.elim (hn ((bound i hi).2 a ha ((isOrdinalM_mem indexOrd hi).1 _ lt)))
  · exact False.elim (hn ((bound i hi).2 a ha ((ord_sub_iff ho (isOrdinalM_mem indexOrd hi)).mpr (.inr eq))))
  · exact gt

theorem tower_height (P : ForcingPoset M) {G : Set M} (hG : IsGenericFilter P G)
    {F : M} (t : Tower F) (pres : IsCardinalM (embedG P hG (index M)))
    (card : IsCardinalM (embedG P hG (κ F))) :
    ∃ h : ForcingExt P hG, HeightSpec (embedG P hG (κ F)) (fun a => h ⬝ₘ a)
      (fun i => embedG P hG (θseq F) ⬝ₘ i) (fun i => embedG P hG (θseq F) ⬝ₘ i) := by
  obtain ⟨h,func,hx⟩ := t.height
  exact ⟨_,tower_height_for P hG t pres card func hx⟩

#print axioms tower_height_for
#print axioms tower_tail
#print axioms tower_height
end E949.Double
