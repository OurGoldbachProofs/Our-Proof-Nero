import PrepTowerExt
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.PrepTower
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable (P : ForcingPoset M) {G : Set M} (hG : IsGenericFilter P G) {F : M}
theorem Tower.lift_height (t : Tower F) (pres : IsCardinalM (embedG P hG (index M)))
    {h : M} (func : IsFuncM h (κ F) (index M))
    (hx : ∀ x, x ∈ₘ κ F → (∃ a, a ∈ₘ (h ⬝ₘ x)) ∧
        ∀ i, i ∈ₘ index M → (h ⬝ₘ x) ⊆ₘ i → x ∈ₘ (θseq F ⬝ₘ i)) :
    IsFuncM (embedG P hG h) (embedG P hG (κ F)) (index (ForcingExt P hG)) ∧
      (∀ x, x ∈ₘ embedG P hG (κ F) → ∃ a, a ∈ₘ (embedG P hG h ⬝ₘ x)) ∧
      ∀ i, i ∈ₘ index (ForcingExt P hG) →
        (embedG P hG (θseq F) ⬝ₘ i) ∈ₘ embedG P hG (κ F) ∧
        ∀ x, x ∈ₘ embedG P hG (κ F) → (embedG P hG h ⬝ₘ x) ⊆ₘ i → x ∈ₘ (embedG P hG (θseq F) ⬝ₘ i) := by
  rw [← index_abs P hG pres]
  refine ⟨(embedG_isFuncM P hG).mpr func,?_,?_⟩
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



#print axioms Tower.lift_height
end E949.PrepTower
