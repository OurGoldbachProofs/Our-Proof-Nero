import PrepTowerSplit
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.PrepTower
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable (P : ForcingPoset M) {G : Set M} (hG : IsGenericFilter P G)

theorem index_abs (pres : IsCardinalM (embedG P hG (index M))) :
    embedG P hG (index M) = index (ForcingExt P hG) := by
  have h := succCardM_spec (omegaM_isCardinal (M := M))
  apply succCardM_unique _ (succCardM_spec omegaM_isCardinal)
  refine ⟨pres,omegaM_isCardinal,?_,?_⟩
  · rw [← embedG_omegaM]
    exact (embedG_mem_iff P hG).mpr h.2.2.1
  · intro c hc card
    obtain ⟨b,hb,rfl⟩ := (mem_embedG_iff P hG _ _).mp hc
    rw [← embedG_omegaM]
    exact (embedG_subM P hG).mpr (h.2.2.2 _ hb (embedG_isCardinalM_down P hG card))

variable {F : M}
theorem Tower.ext_cofinal (t : Tower F) (pres : IsCardinalM (embedG P hG (index M))) :
    IsFuncM (embedG P hG F) (index (ForcingExt P hG)) (embedG P hG (κ F)) ∧
    ∀ x, x ∈ₘ embedG P hG (κ F) →
      ∃ j, j ∈ₘ index (ForcingExt P hG) ∧ x ∈ₘ (embedG P hG F ⬝ₘ j) := by
  rw [← index_abs P hG pres]
  constructor
  · apply (embedG_isFuncM P hG).mpr
    constructor
    · intro p hp
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_prodM.mp (t.func.1 p hp)
      have eq := appM_eq_of_mem t.func hp
      exact opairM_mem_prodM.mpr ⟨ha,eq ▸ t.next ha⟩
    · intro a ha
      obtain ⟨b,hb,hp,uniq⟩ := t.func.2 a ha
      have eq := appM_eq_of_mem t.func hp
      exact ⟨b,eq ▸ t.next ha,hp,uniq⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := (mem_embedG_iff P hG _ _).mp hx
    obtain ⟨i,hi,h⟩ := t.union_iff.mp ha
    exact ⟨_,(embedG_mem_iff P hG).mpr hi,by
      rw [embedG_appM P hG t.func hi]
      exact (embedG_mem_iff P hG).mpr h⟩

theorem Tower.ext_height (t : Tower F) (pres : IsCardinalM (embedG P hG (index M))) :
    ∃ h : ForcingExt P hG, IsFuncM h (embedG P hG (κ F)) (index (ForcingExt P hG)) ∧
      (∀ x, x ∈ₘ embedG P hG (κ F) → ∃ a, a ∈ₘ (h ⬝ₘ x)) ∧
      ∀ i, i ∈ₘ index (ForcingExt P hG) →
        (embedG P hG (θseq F) ⬝ₘ i) ∈ₘ embedG P hG (κ F) ∧
        ∀ x, x ∈ₘ embedG P hG (κ F) → (h ⬝ₘ x) ⊆ₘ i → x ∈ₘ (embedG P hG (θseq F) ⬝ₘ i) := by
  obtain ⟨h,func,hx⟩ := t.height
  rw [← index_abs P hG pres]
  refine ⟨_,(embedG_isFuncM P hG).mpr func,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx',rfl⟩ := (mem_embedG_iff P hG _ _).mp hz
    obtain ⟨a,ha⟩ := (hx x hx').1
    rw [embedG_appM P hG func hx']
    exact ⟨_,(embedG_mem_iff P hG).mpr ha⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := (mem_embedG_iff P hG _ _).mp hj
    rw [embedG_appM P hG t.seq_func hi]
    refine ⟨(embedG_mem_iff P hG).mpr (appM_mem t.seq_func hi),?_⟩
    intro z hz
    obtain ⟨x,hx',rfl⟩ := (mem_embedG_iff P hG _ _).mp hz
    rw [embedG_appM P hG func hx',embedG_subM,embedG_mem_iff]
    exact (hx x hx').2 i hi


theorem Tower.ext_bounded (t : Tower F) (pres : IsCardinalM (embedG P hG (index M)))
    {B : ForcingExt P hG} (sub : B ⊆ₘ embedG P hG (κ F))
    (small : CardLeM B (omegaM (ForcingExt P hG))) :
    ∃ a, a ∈ₘ embedG P hG (κ F) ∧ B ⊆ₘ a := by
  obtain ⟨h,func,_,bound⟩ := t.ext_height P hG pres
  have d := DefFn2.fix_left defFn2_appM h
  have hi : imageM B d ⊆ₘ index (ForcingExt P hG) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (mem_imageM d).mp hy
    exact appM_mem func (sub x hx)
  obtain ⟨i,hmi,le⟩ := CHStage.bounded ⟨omegaM_isCardinal,subM_refl _⟩ hi (CHStage.image_bound d small)
  obtain ⟨ha,lim⟩ := bound i hmi
  refine ⟨_,ha,fun x hx => lim _ (sub x hx) ?_⟩
  exact (isOrdinalM_mem indexOrd hmi).1 _ (le _ ((mem_imageM d).mpr ⟨x,hx,rfl⟩))

theorem Tower.ext_small_levels (t : Tower F) (pres : IsCardinalM (embedG P hG (index M)))
    (card : IsCardinalM (embedG P hG (κ F))) :
    ∃ h : ForcingExt P hG, IsFuncM h (embedG P hG (κ F)) (index (ForcingExt P hG)) ∧
      (∀ x, x ∈ₘ embedG P hG (κ F) → ∃ a, a ∈ₘ (h ⬝ₘ x)) ∧
      ∀ i, i ∈ₘ index (ForcingExt P hG) → ∀ B : ForcingExt P hG,
        B ⊆ₘ embedG P hG (κ F) → (∀ x, x ∈ₘ B → (h ⬝ₘ x) ⊆ₘ i) →
        CardLtM B (embedG P hG (κ F)) := by
  obtain ⟨h,hf,positive,bound⟩ := t.ext_height P hG pres
  refine ⟨h,hf,positive,?_⟩
  intro i hi B sub lev
  obtain ⟨ha,lim⟩ := bound i hi
  refine ⟨cardLeM_of_subM sub,fun eq => not_cardLeM_of_ord_lt card ha ?_⟩
  exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm eq))
    (cardLeM_of_subM (fun x hx => lim x (sub x hx) (lev x hx)))

#print axioms Tower.ext_bounded
#print axioms Tower.ext_small_levels
#print axioms Tower.ext_height
#print axioms Tower.ext_cofinal
end E949.PrepTower
