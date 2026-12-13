import LayerClosure949
import PrepPrepare
import StrongGeneric
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949
open Prep PrepTower

variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC] [Countable M] {F : M}

theorem prepared_from_masters (wf : WellFounded (L_ZFC.Mem (M := M)))
    (t : Tower F) {G : Set M} (hG : IsGenericFilter (prodPoset (Code.poset (κ F)) (Layer.slicePoset (κ F ×ₘ κ F) (seq_regular F))) G)
    (master : Lists.Master (Code.poset (κ F))
      (Layer.slicePoset (κ F ×ₘ κ F) (seq_regular F)))
    (edges : Code.StrongMaster (κ F)
      (Layer.slicePoset (κ F ×ₘ κ F) (seq_regular F))) :
    PreparedModel := by
  have pres := Lists.master_preserve _ _ hG master
  have power := Code.combined_power t master hG
  have eq := index_abs _ hG pres
  obtain ⟨g,dg,range,symm,_,reads⟩ := Code.generic_colour (κ F)
    (Layer.slicePoset (κ F ×ₘ κ F) (seq_regular F)) hG
  have strong := Code.generic_strong _ _ hG wf edges eq g symm reads
  have bounds : ∀ x, x ∈ₘ embedG _ hG (κ F) → ∀ y, y ∈ₘ embedG _ hG (κ F) →
      g x y ∈ₘ index (ForcingExt _ hG) := by
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := (mem_embedG_iff _ hG _ _).mp hx
    obtain ⟨j,hj,rfl⟩ := (mem_embedG_iff _ hG _ _).mp hy
    rw [← eq]
    exact range i j hi hj
  obtain ⟨ht,b,rank,cover,out⟩ := Code.prepare t (Code.merge wf _) hG pres power dg bounds strong
  exact prepared_of_generic wf hG ⟨ht,b,b,rank,cover,out⟩

#print axioms prepared_from_masters
end E949
